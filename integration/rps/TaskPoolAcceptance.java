package oria.integration;

import java.io.IOException;
import java.io.UncheckedIOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.concurrent.CompletableFuture;
import java.util.concurrent.atomic.AtomicReference;
import net.minecraft.gametest.framework.GameTestHelper;
import net.minecraft.gametest.framework.GameTestSequence;
import net.minecraft.nbt.CompoundTag;
import net.minecraft.resources.Identifier;
import net.minecraft.server.MinecraftServer;
import net.minecraft.world.level.gamerules.GameRules;
import net.minecraft.world.level.storage.LevelResource;

final class TaskPoolAcceptance {
    private static final String POINTS = "task.points";
    private static final String[] PACKS = {"task_pool", "pool_stack"};
    // Owner codes follow the first registration of each distinct definition.
    private static final int WORK = 1, RECOVERY = 2, FAIL = 3, SIGNAL = 5, ARENA_A = 7;
    private static final int OWNERS = 16;

    static void run(GameTestHelper t) {
        checkCompletions(t);
        var steps = t.startSequence();
        for (String ns : PACKS) {
            staggered(steps, t, ns);
            cancellation(steps, t, ns);
            sharedHeap(steps, t, ns);
            callsAndFailure(steps, t, ns);
            budgets(steps, t, ns);
        }
        reload(steps, t, false);
        reload(steps, t, true);
        retireDirect(steps, t);
        steps.thenSucceed();
    }

    private static void checkCompletions(GameTestHelper t) {
        var server = t.getLevel().getServer();
        var dispatcher = server.getCommands().getDispatcher();
        var prefix = "task_pool.task:";
        var parsed = dispatcher.parse("function " + prefix, server.createCommandSourceStack());
        var names = dispatcher.getCompletionSuggestions(parsed).join().getList().stream()
            .map(s -> s.getText()).filter(s -> s.startsWith(prefix)).toList();
        var entries = List.of(prefix + "zz_oria/load", prefix + "zzzz/work", prefix + "zzzz/work/cancel");
        t.assertTrue(names.size() > entries.size() && names.subList(0, entries.size()).equals(entries)
            && names.stream().skip(entries.size()).allMatch(name -> name.startsWith(prefix + "zzzzz_oria/")),
            "Unexpected /function completion order: " + names.stream().limit(6).toList());
    }

    private static void command(GameTestHelper t, String text) {
        PlayerAcceptance.server(t, text);
    }

    private static void call(GameTestHelper t, String ns, String path) {
        command(t, "function " + ns + ":" + path);
    }

    private static void set(GameTestHelper t, String holder, int value) {
        command(t, "scoreboard players set " + holder + " " + POINTS + " " + value);
    }

    private static int value(GameTestHelper t, String holder) {
        return TaskAcceptance.get(t, holder, POINTS);
    }

    private static int vm(GameTestHelper t, String ns, String holder) {
        return TaskAcceptance.get(t, holder, ns + ".oria");
    }

    private static void expect(GameTestHelper t, int actual, int expected, String message) {
        t.assertTrue(actual == expected, message + ": expected " + expected + ", got " + actual);
    }

    private static void receipt(GameTestHelper t, String ns, String path, boolean accepted) {
        command(t, "execute store success score #receipt " + POINTS + " run function " + ns + ":" + path);
        expect(t, value(t, "#receipt"), accepted ? 1 : 0, ns + ":" + path);
    }

    private static void count(GameTestHelper t, String ns, int expected) {
        expect(t, vm(t, ns, "#task.live"), expected, ns + " live tasks");
        expect(t, vm(t, ns, "#phase"), 0, ns + " released phase");
    }

    private static CompoundTag slots(GameTestHelper t, String ns) {
        return t.getLevel().getServer().getCommandStorage()
            .get(Identifier.parse(ns + ":runtime")).getCompoundOrEmpty("tasks").getCompoundOrEmpty("slots");
    }

    private static boolean wakePending(GameTestHelper t, String ns) {
        return t.getLevel().getServer().getScheduledEvents().getEventsIds().contains(ns + ":zz_oria/task/resume");
    }

    private static void limit(GameTestHelper t, int quota) {
        t.getLevel().getGameRules().set(GameRules.MAX_COMMAND_SEQUENCE_LENGTH, quota, t.getLevel().getServer());
    }

    private static void resetArenaScores(GameTestHelper t) {
        set(t, "#input.a", 11);
        set(t, "#input.b", 29);
        set(t, "#steps.a", 0);
        set(t, "#steps.b", 0);
        set(t, "#noise", 0);
    }

    private static void pulse(GameTestHelper t, String job, int steps) {
        long tick = t.getLevel().getGameTime();
        expect(t, value(t, "#tick." + job), (int) (tick % Integer.MAX_VALUE), "slice tick " + job);
        expect(t, value(t, "#steps." + job), steps, "slice count " + job);
    }

    private static void staggered(GameTestSequence steps, GameTestHelper t, String ns) {
        steps.thenExecute(() -> {
            limit(t, 8000);
            count(t, ns, 0);
            resetArenaScores(t);
            // This timer is due before A's driver on the third tick.
            command(t, "schedule function " + ns + ":b 3t replace");
            receipt(t, ns, "a", true);
            count(t, ns, 1);
        }).thenIdle(3).thenExecute(() -> {
            count(t, ns, 2);
            pulse(t, "a", 3);
            expect(t, value(t, "#steps.b"), 0, "submission before the driver ran B in the same tick");
        }).thenIdle(1).thenExecute(() -> {
            pulse(t, "a", 4);
            pulse(t, "b", 1);
            for (String slot : new String[]{"s0", "s1"}) {
                t.assertFalse(slots(t, ns).getCompoundOrEmpty(slot).getListOrEmpty("arena").isEmpty(),
                    "parked arena missing in " + slot);
            }
            call(t, ns, "clobber");
            receipt(t, ns, "a-alias", false);
            receipt(t, ns, "plain", false);
            receipt(t, ns, "signal/cancel", false);
            count(t, ns, 2);
        }).thenIdle(1).thenExecute(() -> {
            pulse(t, "b", 2);
            count(t, ns, 1);
            t.assertFalse(slots(t, ns).contains("s1"), "B retained its workspace after completion");
            expect(t, value(t, "#first.b"), 29, "B's first arena object");
            expect(t, value(t, "#later.b"), 30, "B's later arena object");
        }).thenIdle(4).thenExecute(() -> {
            count(t, ns, 0);
            expect(t, value(t, "#first.a"), 11, "A's first arena object");
            expect(t, value(t, "#later.a"), 12, "A's later arena object");
            expect(t, value(t, "#steps.a"), 8, "A completed all pulses");
            expect(t, value(t, "#noise"), 1000, "foreground arena ran between slices");
            t.assertTrue(slots(t, ns).isEmpty(), "completion retained a private workspace");
            t.assertFalse(wakePending(t, ns), "idle pool scheduled another wake");
        });
    }

    private static void cancellation(GameTestSequence steps, GameTestHelper t, String ns) {
        steps.thenExecute(() -> {
            resetArenaScores(t);
            receipt(t, ns, "a", true);
            // Submitted by a timer ordered after A's already scheduled first wake.
            command(t, "schedule function " + ns + ":b 1t replace");
        }).thenIdle(1).thenExecute(() -> {
            count(t, ns, 2);
            pulse(t, "a", 1);
            expect(t, value(t, "#steps.b"), 0, "submission after the driver ran B in the same tick");
        }).thenIdle(1).thenExecute(() -> {
            pulse(t, "b", 1);
            receipt(t, ns, "a-alias/cancel", true);
            count(t, ns, 1);
            expect(t, vm(t, ns, "#task.status." + ARENA_A), 5, "A's cancellation status");
            t.assertFalse(slots(t, ns).contains("s0"), "cancellation retained A's workspace");
            receipt(t, ns, "plain", true);
        }).thenIdle(1).thenExecute(() -> {
            count(t, ns, 0);
            expect(t, value(t, "#steps.a"), 2, "cancelled A resumed during B's slice");
            pulse(t, "b", 2);
            expect(t, value(t, "#plain"), 1, "replacement ran in A's former slot");
            resetArenaScores(t);
            receipt(t, ns, "a", true);
        }).thenIdle(1).thenExecute(() -> {
            pulse(t, "a", 1);
            receipt(t, ns, "a/cancel", true);
            count(t, ns, 0);
            t.assertTrue(wakePending(t, ns), "expected the old callback to remain pending");
            receipt(t, ns, "b", true);
        }).thenIdle(1).thenExecute(() -> {
            pulse(t, "b", 1);
            expect(t, value(t, "#steps.a"), 1, "stale wake resumed the cancelled instance");
        }).thenIdle(1).thenExecute(() -> {
            count(t, ns, 0);
            pulse(t, "b", 2);
        });
    }

    private static void sharedHeap(GameTestSequence steps, GameTestHelper t, String ns) {
        steps.thenExecute(() -> {
            call(t, ns, "reset-shared");
            receipt(t, ns, "split-a", true);
            receipt(t, ns, "split-b", true);
        }).thenIdle(2).thenExecute(() -> {
            count(t, ns, 0);
            call(t, ns, "observe-shared");
            expect(t, value(t, "#shared"), 1, "split increments share one Ref");
            call(t, ns, "reset-shared");
            receipt(t, ns, "commit-a", true);
            receipt(t, ns, "commit-b", true);
        }).thenIdle(2).thenExecute(() -> {
            count(t, ns, 0);
            call(t, ns, "observe-shared");
            expect(t, value(t, "#shared"), 2, "synchronous increments");
            receipt(t, ns, "remember", true);
            receipt(t, ns, "replace", true);
        }).thenIdle(1).thenExecute(() -> {
            count(t, ns, 1);
            call(t, ns, "observe-shared");
            expect(t, value(t, "#shared"), 91, "new persistent root");
            receipt(t, ns, "gc", false);
        }).thenIdle(2).thenExecute(() -> {
            count(t, ns, 0);
            expect(t, value(t, "#oldRef"), 2, "parked task's former root");
            receipt(t, ns, "gc", true);
            t.assertTrue(slots(t, ns).isEmpty(), "finished tasks retained private workspace");
        });
    }

    private static void callsAndFailure(GameTestSequence steps, GameTestHelper t, String ns) {
        steps.thenExecute(() -> {
            set(t, "#input", 3);
            set(t, "#signals", 0);
            set(t, "#effects", 0);
            receipt(t, ns, "start", true);
            receipt(t, ns, "signal", true);
        }).thenWaitUntil(() -> count(t, ns, 0)).thenExecute(() -> {
            expect(t, value(t, "#answer"), 873, "recursive computation");
            expect(t, value(t, "#effects"), 40, "exact recursive effects");
            expect(t, value(t, "#pair"), 21, "multiple result words");
            expect(t, value(t, "#tail"), 210, "tail recursion");
            expect(t, value(t, "#signals"), 1, "shared callee as a task root");
            receipt(t, ns, "recovery", true);
            receipt(t, ns, "fail", true);
        }).thenWaitUntil(() -> count(t, ns, 0)).thenExecute(() -> {
            expect(t, value(t, "#caught"), -7, "caught Failure");
            expect(t, vm(t, ns, "#task.status." + RECOVERY), 2, "recovered owner");
            expect(t, vm(t, ns, "#task.status." + FAIL), 3, "failed owner");
        });
    }

    /** Replace selected pack IDs with compiled variants of the same namespaces. */
    private static Collection<String> selectReplacements(MinecraftServer server, Map<String, String> replacements) {
        var repo = server.getPackRepository();
        var selected = new ArrayList<>(repo.getSelectedIds());
        var directory = server.getWorldPath(LevelResource.DATAPACK_DIR);
        for (var replacement : replacements.entrySet()) {
            String from = replacement.getKey(), to = replacement.getValue();
            int index = selected.indexOf("file/" + from);
            if (index < 0) throw new IllegalStateException("Pack is not selected: " + from);
            try {
                Files.move(Path.of(to), directory.resolve(to));
            } catch (IOException e) {
                throw new UncheckedIOException(e);
            }
            selected.set(index, "file/" + to);
        }
        repo.reload();
        return selected;
    }

    private static void afterReload(GameTestSequence steps, GameTestHelper t,
            AtomicReference<CompletableFuture<Void>> future, Runnable check) {
        steps.thenWaitUntil(() -> t.assertTrue(future.get().isDone(), "resource reload pending"))
            .thenIdle(2).thenExecute(() -> {
                t.assertFalse(future.get().isCompletedExceptionally(), "resource reload failed");
                check.run();
            });
    }

    private static void budgets(GameTestSequence steps, GameTestHelper t, String ns) {
        steps.thenExecute(() -> {
            int max = 0;
            for (int i = 1; i <= OWNERS; i++) {
                max = Math.max(max, vm(t, ns, "#task.minimum." + i));
            }
            limit(t, vm(t, ns, "#task.driver") + 2 * max);
            receipt(t, ns, "plain", true);
            receipt(t, ns, "signal", true);
        }).thenIdle(1).thenExecute(() -> {
            count(t, ns, 1);
            expect(t, vm(t, ns, "#task.slices." + SIGNAL), 1, "progress at the full-round minimum");
        }).thenIdle(1).thenExecute(() -> {
            count(t, ns, 0);
            int runnable = vm(t, ns, "#task.minimum." + SIGNAL);
            t.assertTrue(runnable < vm(t, ns, "#task.minimum." + WORK), "budget fixture needs distinct minima");
            limit(t, vm(t, ns, "#task.driver") + 2 * runnable);
            receipt(t, ns, "start", true);
            receipt(t, ns, "signal", true);
        }).thenIdle(1).thenExecute(() -> {
            count(t, ns, 1);
            expect(t, vm(t, ns, "#task.status." + WORK), 4, "insufficient share status");
            expect(t, vm(t, ns, "#task.slices." + WORK), 0, "rejected slot entered its continuation");
            expect(t, vm(t, ns, "#task.slices." + SIGNAL), 1, "cheaper task still progressed");
        }).thenIdle(1).thenExecute(() -> {
            count(t, ns, 0);
            limit(t, vm(t, ns, "#task.driver") - 1);
            receipt(t, ns, "start", true);
            receipt(t, ns, "signal", true);
        }).thenIdle(1).thenExecute(() -> {
            count(t, ns, 0);
            expect(t, vm(t, ns, "#task.status." + WORK), 4, "error-only callback retired A");
            expect(t, vm(t, ns, "#task.status." + SIGNAL), 4, "error-only callback retired B");
            t.assertFalse(wakePending(t, ns), "budget errors rescheduled the empty pool");
        });
    }

    private static void reload(GameTestSequence steps, GameTestHelper t, boolean changeLayout) {
        var future = new AtomicReference<CompletableFuture<Void>>();
        int[] stopped = {0};
        steps.thenExecute(() -> {
            limit(t, 8000);
            set(t, "#holding", 0);
            set(t, "#input.a", 1);
            for (String ns : PACKS) {
                receipt(t, ns, "hold-a", true);
                receipt(t, ns, "hold-b", true);
            }
        }).thenIdle(1).thenExecute(() -> {
            expect(t, value(t, "#holding"), 4, "two live continuations in each pack before reload");
            for (String ns : PACKS) {
                count(t, ns, 2);
                for (String key : new String[]{"s0", "s1"}) {
                    var slot = slots(t, ns).getCompoundOrEmpty(key);
                    t.assertTrue(slot.contains("stack") && !slot.getListOrEmpty("arena").isEmpty(),
                        "expected a parked stack and arena in " + ns + "/" + key);
                }
            }
            var server = t.getLevel().getServer();
            var selected = changeLayout ? selectReplacements(server, Map.of("task-pool", "task-pool-one",
                "task-pool-stack", "task-pool-stack-none")) : server.getPackRepository().getSelectedIds();
            future.set(server.reloadResources(selected));
        });
        afterReload(steps, t, future, () -> {
            var server = t.getLevel().getServer();
            if (changeLayout) {
                t.assertTrue(server.getFunctions().get(Identifier.parse("pool_stack:hold-a")).isEmpty(),
                    "taskless replacement still exports a launcher");
            }
            for (String ns : PACKS) {
                count(t, ns, 0);
                var data = server.getCommandStorage().get(Identifier.parse(ns + ":runtime")).getCompoundOrEmpty("tasks");
                t.assertFalse(data.contains("slots"), "reload retained private slots in " + ns);
                t.assertFalse(wakePending(t, ns), "stale wake kept a reloaded pack active");
                set(t, "#shared", -1);
                receipt(t, ns, "observe-shared", true);
                expect(t, value(t, "#shared"), 91, "reload preserved the shared heap");
            }
            set(t, "#shared", -1);
            receipt(t, "task_pool.task.s0", "observe", true);
            expect(t, value(t, "#shared"), 0, "the neighboring pack retained its own Ref");
            stopped[0] = value(t, "#holding");
        });
        steps.thenIdle(2).thenExecute(() ->
            expect(t, value(t, "#holding"), stopped[0], "old continuation effects after reload"));
    }

    private static void retireDirect(GameTestSequence steps, GameTestHelper t) {
        var future = new AtomicReference<CompletableFuture<Void>>();
        String ns = "task_pool";
        String neighbor = "task_pool.task";
        steps.thenExecute(() -> receipt(t, ns, "hold-a", true)).thenIdle(1).thenExecute(() -> {
            var server = t.getLevel().getServer();
            var data = server.getCommandStorage().get(Identifier.parse(ns + ":runtime")).getCompoundOrEmpty("tasks");
            t.assertTrue(data.contains("stack") && !data.getListOrEmpty("arena").isEmpty(), "direct task parked");
            var parked = data.copy();
            set(t, "#noise", 7);
            receipt(t, neighbor, "zz_oria/load", true);
            expect(t, value(t, "#noise"), 1007, "neighbor's public entry");
            receipt(t, neighbor, "zzzz/work", true);
            t.assertTrue(server.getScheduledEvents().getEventsIds().contains(neighbor + ":zzzzz_oria/task/resume"),
                "neighbor scheduled its own wake");
            t.assertTrue(wakePending(t, ns) && parked.equals(server.getCommandStorage()
                .get(Identifier.parse(ns + ":runtime")).getCompoundOrEmpty("tasks")), "neighbor changed the parked task");
        }).thenIdle(1).thenExecute(() -> {
            expect(t, vm(t, ns, "#task.phase"), 1, "parent parked again");
            expect(t, vm(t, neighbor, "#task.phase"), 1, "neighbor parked independently");
            receipt(t, neighbor, "zzzz/work/cancel", true);
            expect(t, vm(t, ns, "#task.phase"), 1, "neighbor cancellation left the parent active");
            var server = t.getLevel().getServer();
            future.set(server.reloadResources(selectReplacements(server, Map.of("task-pool-one", "task-pool-none"))));
        });
        afterReload(steps, t, future, () -> {
            var data = t.getLevel().getServer().getCommandStorage().get(Identifier.parse(ns + ":runtime")).getCompoundOrEmpty("tasks");
            t.assertFalse(data.contains("stack") || data.contains("arena"), "taskless load retained the direct task");
            expect(t, vm(t, ns, "#task.phase"), 0, "direct task released");
            count(t, ns, 0);
            set(t, "#shared", -1);
            receipt(t, ns, "observe-shared", true);
            expect(t, value(t, "#shared"), 91, "direct retirement preserved the shared heap");
        });
    }
}
