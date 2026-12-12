package oria.integration;

import java.util.Objects;
import net.minecraft.core.registries.Registries;
import net.minecraft.gametest.framework.GameTestHelper;
import net.minecraft.gametest.framework.TestFunctionLoader;
import net.minecraft.resources.Identifier;
import net.minecraft.resources.ResourceKey;
import net.minecraft.world.scores.ScoreHolder;

/** Observe a generated pack's managed scoreboard across native loads and task slices. */
public final class ScoreTableAcceptance {
    public static void main(String[] args) throws Exception {
        TestFunctionLoader.registerLoader(registrar -> registrar.accept(
            ResourceKey.create(Registries.TEST_FUNCTION, Identifier.parse("rps_test:game")), ScoreTableAcceptance::run));
        net.minecraft.gametest.Main.main(args);
    }

    private static String cell(String ns, String table, int index) {
        return "#g." + ns + ":" + table + ":" + index;
    }

    private static Integer get(GameTestHelper t, String ns, String holder) {
        var board = t.getLevel().getScoreboard();
        var objective = board.getObjective(ns + ".oria");
        if (objective == null) return null;
        var score = board.getPlayerScoreInfo(ScoreHolder.forNameOnly(holder), objective);
        return score == null ? null : score.value();
    }

    private static void expect(GameTestHelper t, String ns, String holder, Integer expected) {
        Integer actual = get(t, ns, holder);
        t.assertTrue(Objects.equals(actual, expected), ns + " " + holder + ": expected " + expected + ", got " + actual);
    }

    private static void set(GameTestHelper t, String ns, String holder, int v) {
        PlayerAcceptance.server(t, "scoreboard players set " + holder + " " + ns + ".oria " + v);
    }

    private static void call(GameTestHelper t, String ns, String fn) {
        PlayerAcceptance.server(t, "function " + ns + ":" + fn);
    }

    private static void ready(GameTestHelper t, String ns, boolean healthy) {
        expect(t, ns, "#ready", healthy ? 1 : 0);
        expect(t, ns, "#panic", healthy ? 0 : 1);
    }

    private static void exerciseLoad(GameTestHelper t, String ns) {
        String total = cell(ns, "total", 0), weight = cell(ns, "weights", 1);
        String a = cell(ns, "buffer/lanes", 0), b = cell(ns, "buffer/lanes", 1), c = cell(ns, "buffer/lanes", 2);
        ready(t, ns, true);
        expect(t, ns, total, 3);
        expect(t, ns, a, 11);
        expect(t, ns, b, 29);
        expect(t, ns, c, -17);
        expect(t, ns, weight, -7);
        call(t, ns, "update");
        expect(t, ns, total, -74);
        expect(t, ns, a, 11);
        expect(t, ns, b, 4);
        expect(t, ns, c, -17);

        call(t, ns, "update");
        expect(t, ns, b, 4);
        expect(t, ns, total, -151);

        PlayerAcceptance.server(t, "data modify storage " + ns + ":memo stamp set value 73");
        set(t, ns, weight, 999);
        call(t, ns, "zz_oria/load");
        ready(t, ns, true);
        expect(t, ns, weight, -7);
        expect(t, ns, total, -151);
        expect(t, ns, b, 4);

        var storage = t.getLevel().getServer().getCommandStorage();
        var id = Identifier.parse(ns + ":persistent");
        var manifest = storage.get(id).copy();
        t.assertTrue(manifest.contains("scores") && manifest.contains("globals"), ns + " expected both resource manifests");
        var incompatible = manifest.copy();
        incompatible.putString("scores", "other schema");
        storage.set(id, incompatible);
        call(t, ns, "zz_oria/load");
        ready(t, ns, false);
        call(t, ns, "advance");
        expect(t, ns, total, -151);
        storage.set(id, manifest);
        call(t, ns, "zz_oria/load");
        ready(t, ns, true);

        PlayerAcceptance.server(t, "scoreboard players reset " + b + " " + ns + ".oria");
        call(t, ns, "zz_oria/load");
        ready(t, ns, false);
        expect(t, ns, b, null);
        expect(t, ns, a, 11);
        call(t, ns, "advance");
        expect(t, ns, total, -151);
        t.assertTrue(storage.get(Identifier.parse(ns + ":memo")).getIntOr("stamp", -1) == 73,
            ns + " score initialization changed an existing native document");
        set(t, ns, b, 4);
        call(t, ns, "zz_oria/load");
        ready(t, ns, true);
    }

    private static void reload(GameTestHelper t, String[] variants) {
        for (String ns : variants) {
            set(t, ns, cell(ns, "weights", 1), 999);
            set(t, ns, "#c.-7", 777);
        }
        var server = t.getLevel().getServer();
        var loaded = server.reloadResources(server.getPackRepository().getSelectedIds());
        t.startSequence().thenWaitUntil(() -> t.assertTrue(loaded.isDone(), "resource reload pending"))
            .thenIdle(2).thenExecute(() -> {
                t.assertFalse(loaded.isCompletedExceptionally(), "resource reload failed");
                for (String ns : variants) {
                    ready(t, ns, true);
                    expect(t, ns, cell(ns, "weights", 1), -7);
                    expect(t, ns, "#c.-7", -7);
                    expect(t, ns, cell(ns, "total", 0), -140);
                    expect(t, ns, cell(ns, "buffer/lanes", 2), 7);
                }
            }).thenSucceed();
    }

    private static void run(GameTestHelper t) {
        String[] variants = {"scores_128", "scores_8", "scores_6"};
        for (String ns : variants) exerciseLoad(t, ns);
        int[] index = {0};
        boolean[] launched = {false}, intervened = {false};
        t.onEachTick(() -> {
            if (index[0] == variants.length) return;
            String ns = variants[index[0]];
            if (!launched[0]) {
                call(t, ns, "observe");
                launched[0] = true;
                return;
            }
            if (!intervened[0] && Objects.equals(get(t, ns, "#task.slices"), 1)
                    && Objects.equals(get(t, ns, "#task.phase"), 1)) {
                call(t, ns, "advance");
                intervened[0] = true;
            }
            if (!Objects.equals(get(t, ns, "#task.phase"), 0)) return;
            t.assertTrue(intervened[0], ns + " never exposed the forced-yield boundary");
            expect(t, ns, "#task.status", 2);
            expect(t, ns, cell(ns, "buffer/lanes", 2), 7);
            expect(t, ns, cell(ns, "total", 0), -140);
            if (++index[0] == variants.length) reload(t, variants);
            else {
                launched[0] = false;
                intervened[0] = false;
            }
        });
    }
}
