package oria.integration;

import java.util.Arrays;
import java.util.Random;
import net.minecraft.core.BlockPos;
import net.minecraft.core.registries.Registries;
import net.minecraft.gametest.framework.GameTestHelper;
import net.minecraft.gametest.framework.TestFunctionLoader;
import net.minecraft.nbt.CompoundTag;
import net.minecraft.nbt.IntArrayTag;
import net.minecraft.nbt.IntTag;
import net.minecraft.nbt.ListTag;
import net.minecraft.nbt.LongTag;
import net.minecraft.nbt.StringTag;
import net.minecraft.nbt.Tag;
import net.minecraft.resources.Identifier;
import net.minecraft.resources.ResourceKey;
import net.minecraft.world.level.gamerules.GameRules;
import net.minecraft.world.scores.ScoreHolder;

/** Sort runtime NBT inputs using the generated program and native storage. */
public final class MergeSortAcceptance {
    private static final Identifier STORE = Identifier.parse("merge_sort:state");

    public static void main(String[] args) throws Exception {
        TestFunctionLoader.registerLoader(registrar -> registrar.accept(
            ResourceKey.create(Registries.TEST_FUNCTION, Identifier.parse("rps_test:game")), MergeSortAcceptance::run));
        net.minecraft.gametest.Main.main(args);
    }

    private static int score(GameTestHelper t, String ns, String holder) {
        var board = t.getLevel().getScoreboard();
        var value = board.getPlayerScoreInfo(ScoreHolder.forNameOnly(holder), board.getObjective(ns + ".oria"));
        return value == null ? 0 : value.value();
    }

    private static void seed(GameTestHelper t, int[] input) {
        var store = t.getLevel().getServer().getCommandStorage();
        var data = store.get(STORE);
        var list = new ListTag();
        for (int n : input) list.add(IntTag.valueOf(n));
        data.put("input", list);
        store.set(STORE, data);
    }

    private static void seedInvalid(GameTestHelper t) {
        var store = t.getLevel().getServer().getCommandStorage();
        var data = store.get(STORE);
        var list = new ListTag();
        list.add(StringTag.valueOf("not a number"));
        list.add(IntTag.valueOf(0));
        data.put("input", list);
        store.set(STORE, data);
    }

    private static void check(GameTestHelper t, String key, int[] expected) {
        var data = t.getLevel().getServer().getCommandStorage().get(STORE);
        t.assertTrue(data.contains(key), "missing sorting " + key);
        var values = data.getListOrEmpty(key);
        t.assertTrue(values.size() == expected.length, "sorting changed " + key + " length");
        for (int i = 0; i < expected.length; i++) {
            t.assertTrue(values.get(i).equals(IntTag.valueOf(expected[i])),
                key + "[" + i + "] differs from expected " + expected[i]);
        }
    }

    private static void clean(GameTestHelper t, String ns, String path) {
        var rt = t.getLevel().getServer().getCommandStorage().get(Identifier.parse(ns + ":runtime"));
        for (String key : new String[]{"arena", "draft", "nbt_input", "heap_arg", "memory_arg"})
            t.assertFalse(rt.contains(key), ns + ":" + path + " retained " + key);
        t.assertTrue(rt.getCompoundOrEmpty("macro").isEmpty(), ns + ":" + path + " retained macro arguments");
    }

    private static boolean runEntry(GameTestHelper t, String ns, String path) {
        PlayerAcceptance.server(t, "scoreboard players set #entry_success " + ns + ".oria -1");
        PlayerAcceptance.server(t, "function " + ns + ":" + path);
        int status = score(t, ns, "#entry_success");
        t.assertTrue(status == 0 || status == 1, ns + ":" + path + " did not return a receipt");
        clean(t, ns, path);
        return status == 1;
    }

    private static void entry(GameTestHelper t, String ns, String path) {
        t.assertTrue(runEntry(t, ns, path), ns + ":" + path + " failed");
    }

    private static Tag nested(int depth, int leaf) {
        Tag tag = IntTag.valueOf(leaf);
        for (int i = 0; i < depth; i++) {
            var parent = new CompoundTag();
            parent.put("k", tag);
            tag = parent;
        }
        return tag;
    }

    private static void compareDeepValues(GameTestHelper t, String ns) {
        var store = t.getLevel().getServer().getCommandStorage();
        var id = Identifier.parse("typed_nbt:comparison");
        for (int depth : new int[]{506, 507, 508}) {
            for (int leaf : new int[]{1, 2}) {
                var input = new CompoundTag();
                input.put("left", nested(depth, 1));
                input.put("right", nested(depth, leaf));
                store.set(id, input);
                boolean success = runEntry(t, ns, "documents/compare");
                int result = store.get(id).getIntOr("equal", -1);
                t.assertTrue(success ? result == (leaf == 1 ? 1 : 0) : depth == 508 && result == -1,
                    "Incorrect NBT comparison at depth " + depth + ", leaf " + leaf + ", result " + result);
            }
        }
        store.set(id, new CompoundTag());
    }

    private static void ensureRandomEntity(GameTestHelper t, String ns) {
        var pos = t.absolutePos(BlockPos.ZERO);
        String at = pos.getX() + " " + pos.getY() + " " + pos.getZ();
        t.assertFalse(runEntry(t, ns, "documents/marker"), "Empty entity selection succeeded");
        PlayerAcceptance.server(t, "summon minecraft:marker " + at + " {Tags:['oria.ensure','oria.ensure.first'],data:{value:0}}");
        PlayerAcceptance.server(t, "summon minecraft:marker " + at + " {Tags:['oria.ensure','oria.ensure.second'],data:{value:0}}");
        String countWrites = "execute store result score #marked " + ns +
            ".oria if entity @e[tag=oria.ensure,nbt={data:{value:1}}]";
        t.assertFalse(runEntry(t, ns, "documents/matching_marker"), "Ambiguous entity selection succeeded");
        PlayerAcceptance.server(t, countWrites);
        t.assertTrue(score(t, ns, "#marked") == 0, "Ambiguous entity selection modified a marker");
        entry(t, ns, "documents/marker");
        PlayerAcceptance.server(t, countWrites);
        t.assertTrue(score(t, ns, "#marked") == 1, "Expected exactly one entity to receive the write");
        PlayerAcceptance.server(t, "data modify entity @e[tag=oria.ensure.first,limit=1] data.value set value 1");
        for (int i = 0; i < 64; i++) {
            PlayerAcceptance.server(t, "data modify entity @e[tag=oria.ensure.second,limit=1] data.value set value 0");
            entry(t, ns, "documents/marker");
        }
        PlayerAcceptance.server(t, "kill @e[tag=oria.ensure]");
    }

    private static void snapshotFilters(GameTestHelper t) {
        PlayerAcceptance.server(t, "scoreboard objectives add snapshot.index dummy");
        var store = t.getLevel().getServer().getCommandStorage();
        for (String ns : new String[]{"snapshot_registers", "snapshot_stack"}) {
            var docs = Identifier.parse(ns + ":docs");
            // Successful zero, absent matching row, absent source, and reuse after failure.
            for (int[] sample : new int[][]{{0, 0, 1}, {1, -7, 1}, {2, -9, 0}, {0, 0, 1}}) {
                PlayerAcceptance.server(t, "scoreboard players set #index snapshot.index " + sample[0]);
                entry(t, ns, "match");
                t.assertTrue(store.get(docs).getIntOr("result", -100) == sample[1], ns + " snapshot query");
                entry(t, ns, "present");
                t.assertTrue(store.get(docs).getIntOr("result", -100) == sample[2], ns + " snapshot receipt");
            }
        }
    }

    private static void run(GameTestHelper t) {
        snapshotFilters(t);
        for (String ns : new String[]{"typed_nbt", "typed_nbt_stack"}) {
            clean(t, ns, "initialization");
            for (String name : new String[]{"forward", "alias", "indices", "resize", "call", "failure", "join",
                    "duplicate-keys", "cleared-length", "root-number"}) {
                entry(t, ns, "memory/" + name);
            }
            entry(t, ns, "documents/list");
            entry(t, ns, "documents/string");
            entry(t, ns, "documents/snapshot");
            entry(t, ns, "documents/filters");
            entry(t, ns, "documents/ensure");
            entry(t, ns, "documents/range");
            ensureRandomEntity(t, ns);
            compareDeepValues(t, ns);
            var docs = t.getLevel().getServer().getCommandStorage().get(Identifier.parse(ns + ":documents"));
            var edits = docs.getCompoundOrEmpty("edits");
            var wide = docs.getCompoundOrEmpty("wide");
            t.assertTrue(LongTag.valueOf(9007199254740993L).equals(wide.get("counter")) &&
                new IntArrayTag(new int[]{-2, 7}).equals(wide.get("samples")), ns + " snapshot lost tag or payload: " + wide);
            var list = edits.getListOrEmpty("dst");
            int[] expected = {1, 8, 9, 3, 4, 1, 8, 9, 3};
            t.assertTrue(list.size() == expected.length && edits.getListOrEmpty("src").isEmpty(), ns + " list lengths: " + edits);
            for (int i = 0; i < expected.length; ++i)
                t.assertTrue(list.get(i).equals(IntTag.valueOf(expected[i])), ns + " at " + i + ": " + list);
            t.assertTrue(edits.getStringOr("part", "").equals("🙂") && edits.getStringOr("text", "").equals("A🙂Z"),
                ns + " UTF-16 slice: " + edits);
        }
        PlayerAcceptance.server(t, "function typed_nbt:run");
        var typed = t.getLevel().getServer().getCommandStorage().get(Identifier.parse("typed_nbt:result"));
        var typedValues = typed.getListOrEmpty("values");
        t.assertTrue(typedValues.size() == 1 && typedValues.get(0).equals(IntTag.valueOf(8)),
            "typed NBT update/copy/clear result is incorrect: " + typed +
            ", entry=" + score(t, "typed_nbt", "#entry_success") +
            ", ok=" + score(t, "typed_nbt", "#nbt_ok"));
        t.assertTrue(typed.contains("empty") && typed.getListOrEmpty("empty").isEmpty(),
            "typed NBT out-of-bounds assignment did not fail");
        var nested = typed.getCompoundOrEmpty("nested");
        t.assertTrue(nested.getCompoundOrEmpty("item").getIntOr("score", -1) == 41 &&
            nested.getListOrEmpty("colors").get(0).equals(StringTag.valueOf("red")),
            "derived nested record/enum encoding is incorrect");
        t.assertTrue(typed.getIntOr("persistentRead", -1) == 23,
            "persistent snapshot scalar query is incorrect");
        PlayerAcceptance.server(t, "function typed_nbt:gc");
        PlayerAcceptance.server(t, "function typed_nbt:restore");
        var snapshot = t.getLevel().getServer().getCommandStorage()
            .get(Identifier.parse("typed_nbt:result")).getListOrEmpty("snapshot");
        t.assertTrue(snapshot.size() == 1 && snapshot.get(0).equals(IntTag.valueOf(8)),
            "snapshot changed after source mutation, arena reset, or collection");
        String[] streamPacks = {"streams", "streams_stack"};
        for (String ns : streamPacks) {
            entry(t, ns, "words");
            entry(t, ns, "order");
        }
        t.getLevel().getGameRules().set(GameRules.MAX_COMMAND_SEQUENCE_LENGTH, 2048, t.getLevel().getServer());
        for (String ns : streamPacks) PlayerAcceptance.server(t, "function " + ns + ":sparse");
        String[] arrayPacks = {"nbt_array", "nbt_array_stack"};
        for (String ns : arrayPacks) PlayerAcceptance.server(t, "function " + ns + ":fill");
        PlayerAcceptance.server(t, "function snapshot_yield:retain");
        int[] reverse = new int[65];
        for (int i = 0; i < reverse.length; i++) reverse[i] = reverse.length - i;
        int[] random = new Random(907).ints(129, -100, 101).toArray();
        int[][] inputs = {
            {3, -2, 3, 0, 1}, {}, {Integer.MIN_VALUE},
            {Integer.MAX_VALUE, 0, Integer.MIN_VALUE, -1, Integer.MAX_VALUE, Integer.MIN_VALUE, 1},
            {-5, -1, 0, 0, 1, Integer.MAX_VALUE},
            {-5, -1, 0, 0, 1, Integer.MAX_VALUE},
            {7, 7, 7, 7, 7, 7, 7}, reverse, random
        };
        String[] variants = {"merge_sort", "merge_sort_stack"};
        int[] variant = {0};
        int[] example = {0};
        boolean[] started = {false};
        boolean[] cancelled = {false};
        boolean[] fixturesFinished = {false};
        int[] recovered = {0, Integer.MIN_VALUE, 3, -2};
        int[] previous = random.clone();
        Arrays.sort(previous);
        t.onEachTick(() -> {
            if (!fixturesFinished[0]) {
                boolean waiting = false;
                for (String streamNs : streamPacks) {
                    if (score(t, streamNs, "#task.phase") == 0) {
                        t.assertTrue(score(t, streamNs, "#task.status") == 2 &&
                            score(t, streamNs, "#task.parks") > 0, streamNs + " sparse zip failed to park and finish");
                    } else {
                        waiting = true;
                        var store = t.getLevel().getServer().getCommandStorage();
                        var workspace = store.get(Identifier.parse(streamNs + ":runtime")).getCompoundOrEmpty("tasks");
                        t.assertTrue(workspace.getListOrEmpty("arena").isEmpty(), streamNs + " allocated stream elements");
                        if (score(t, streamNs, "#task.parks") > 0 && score(t, streamNs, "#g." + streamNs + ":captured:0") == 7)
                            entry(t, streamNs, "replace");
                    }
                }
                for (String arrayNs : arrayPacks) {
                    if (score(t, arrayNs, "#task.phase") != 0) {
                        waiting = true;
                        continue;
                    }
                    t.assertTrue(score(t, arrayNs, "#task.status") == 2 && score(t, arrayNs, "#task.parks") > 0,
                        arrayNs + " batch append failed to park and finish");
                    var storage = t.getLevel().getServer().getCommandStorage();
                    t.assertFalse(storage.get(Identifier.parse(arrayNs + ":runtime")).getCompoundOrEmpty("tasks").contains("arena"),
                        arrayNs + " retained the batch template");
                }
                if (waiting || score(t, "snapshot_yield", "#task.phase") != 0) return;
                var docs = t.getLevel().getServer().getCommandStorage().get(Identifier.parse("snapshot_yield:docs"));
                t.assertTrue(score(t, "snapshot_yield", "#task.status") == 2 &&
                    score(t, "snapshot_yield", "#task.slices") >= 2 &&
                    docs.getListOrEmpty("needles").getCompoundOrEmpty(0).getStringOr("name", "").equals("edited") &&
                    docs.getIntOr("result", -100) == 0, "snapshot did not retain its original value across yield");
                fixturesFinished[0] = true;
            }
            String ns = variants[variant[0]];
            int job = example[0];
            int[] input = job < inputs.length ? inputs[job] :
                job == inputs.length + 2 ? recovered : random;
            if (!started[0]) {
                if (job == inputs.length) seedInvalid(t);
                else seed(t, input);
                PlayerAcceptance.server(t, "function " + ns + ":sort");
                started[0] = true;
                cancelled[0] = false;
            }
            if (score(t, ns, "#task.phase") != 0) {
                var workspace = t.getLevel().getServer().getCommandStorage().get(Identifier.parse(ns + ":runtime")).getCompoundOrEmpty("tasks");
                t.assertTrue(workspace.getListOrEmpty("arena").size() <= 2,
                    "sorting allocated per-element snapshots");
                if (job == inputs.length + 1 && score(t, ns, "#task.slices") >= 2) {
                    PlayerAcceptance.server(t, "function " + ns + ":sort/cancel");
                    cancelled[0] = true;
                } else return;
            }
            if (job == inputs.length) {
                t.assertTrue(score(t, ns, "#task.status") == 3, "non-numeric head did not fail sorting");
                check(t, "output", previous);
            } else if (job == inputs.length + 1) {
                t.assertTrue(cancelled[0] && score(t, ns, "#task.status") == 5, "sorting cancellation failed");
                check(t, "input", input);
                check(t, "output", previous);
            } else {
                int[] expected = input.clone();
                Arrays.sort(expected);
                t.assertTrue(score(t, ns, "#task.status") == 2,
                    ns + " sorting case " + job + " failed with status " + score(t, ns, "#task.status"));
                check(t, "input", input);
                check(t, "output", expected);
                if (input.length >= 65) {
                    t.assertTrue(score(t, ns, "#task.slices") > 1, "sorting did not cross ticks");
                    t.assertTrue(score(t, ns, "#task.parks") > 0, "sorting did not park for fuel");
                }
            }
            var workspace = t.getLevel().getServer().getCommandStorage().get(Identifier.parse(ns + ":runtime")).getCompoundOrEmpty("tasks");
            for (String key : new String[]{"arena", "draft", "nbt_args", "nbt_input"})
                t.assertTrue(!workspace.contains(key), "sorting workspace survived completion: " + key);
            t.assertTrue(workspace.getCompoundOrEmpty("macro").isEmpty(),
                "sorting macro scratch survived completion");
            started[0] = false;
            if (++example[0] == inputs.length + 3) {
                example[0] = 0;
                if (++variant[0] == variants.length) t.succeed();
            }
        });
    }
}
