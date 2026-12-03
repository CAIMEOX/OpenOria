package oria.integration;

import java.util.ArrayList;
import java.util.List;
import net.minecraft.commands.CommandSourceStack;
import net.minecraft.core.BlockPos;
import net.minecraft.gametest.framework.GameTestHelper;
import net.minecraft.world.phys.Vec3;
import net.minecraft.world.scores.ScoreHolder;

/** Paired store callbacks observed in a single command context on the pinned server. */
final class StoreReceipts {
    private static final String OBJ = "oria.receipt";
    private static final int DIRTY = 777;
    private record Probe(String label, String command, int success, int result) {}

    private static int read(GameTestHelper t, String holder) {
        var board = t.getLevel().getScoreboard();
        return board.getPlayerScoreInfo(ScoreHolder.forNameOnly(holder), board.getObjective(OBJ)).value();
    }

    static void check(GameTestHelper t) {
        CommandSourceStack source = t.getLevel().getServer().createCommandSourceStack().withLevel(t.getLevel())
            .withPosition(Vec3.atCenterOf(t.absolutePos(BlockPos.ZERO)));
        var mc = (java.util.function.Consumer<String>) cmd -> PlayerAcceptance.command(t, source, cmd);
        String storage = "storage rps_test:receipts ";
        String get = "data get " + storage;
        String modify = "data modify " + storage;
        String fn = "function rps_test:receipts/";
        String marker = "@e[type=minecraft:marker,tag=oria_receipt]";
        String nobody = "@e[type=minecraft:marker,tag=oria_receipt_absent]";
        mc.accept("scoreboard objectives add " + OBJ + " dummy");
        mc.accept("data merge storage rps_test:receipts {n:19,word:'abc',list:[1,2],ok:{p:'n'},absent:{p:'missing'},oob:{p:'list[19]'},bad:{p:'invalid trailing path'},empty:{}}");
        mc.accept("scoreboard players set #n " + OBJ + " 19");
        mc.accept("scoreboard players set #z " + OBJ + " 0");
        mc.accept("scoreboard players reset #unset " + OBJ);
        mc.accept("kill " + marker);
        for (int i=0; i<2; i++) mc.accept("summon minecraft:marker ~ ~ ~ {Tags:['oria_receipt']}");

        var cases = List.of(
            new Probe("get-number", get+"n", 1,19),
            new Probe("get-missing", get+"missing", 0,0),
            new Probe("get-index-oob", get+"list[19]", 0,0),
            new Probe("get-string-length", get+"word", 1,3),
            new Probe("get-scaled-string", get+"word 1", 0,0),
            new Probe("if-data-present", "execute if data "+storage+"list[]", 1,2),
            new Probe("if-data-missing", "execute if data "+storage+"missing", 0,0),
            new Probe("set-change", modify+"n set value 23", 1,1),
            new Probe("set-unchanged", modify+"n set value 23", 0,0),
            new Probe("set-index-oob", modify+"list[19] set value 9", 0,0),
            new Probe("append-change", modify+"list append value 9", 1,1),
            new Probe("append-scalar", modify+"n append value 9", 0,0),
            new Probe("remove-change", "data remove "+storage+"list[2]", 1,1),
            new Probe("remove-index-oob", "data remove "+storage+"list[19]", 0,0),
            new Probe("score-get", "scoreboard players get #n "+OBJ, 1,19),
            new Probe("score-unset-get", "scoreboard players get #unset "+OBJ, 0,0),
            new Probe("score-operation", "scoreboard players operation #n "+OBJ+" += #n "+OBJ, 1,38),
            new Probe("score-div-zero", "scoreboard players operation #n "+OBJ+" /= #z "+OBJ, 0,0),
            new Probe("score-unset-target", "scoreboard players operation #unset "+OBJ+" = #n "+OBJ, 1,38),
            new Probe("score-selector-empty", "scoreboard players set "+nobody+" "+OBJ+" 0", 0,0),
            new Probe("score-selector-two", "scoreboard players set "+marker+" "+OBJ+" 0", 1,0),
            new Probe("data-selector-empty", "data get entity @e[tag=oria_receipt_absent,limit=1] UUID", 0,0),
            new Probe("data-selector-one", "data get entity @e[type=minecraft:marker,tag=oria_receipt,limit=1] UUID", 1,4),
            new Probe("selector-empty-executor", "tag "+nobody+" add noted", 0,0),
            new Probe("selector-two-executor", "tag "+marker+" add noted", 1,2),
            new Probe("fork-empty", "execute as "+nobody+" run "+get+"n", DIRTY,DIRTY),
            new Probe("fork-two", "execute as "+marker+" run "+get+"n", 1,23),
            new Probe("guard-false", "execute if score #z "+OBJ+" matches 1 run "+get+"n", DIRTY,DIRTY),
            new Probe("helper-value", fn+"value", 1,17),
            new Probe("helper-fail", fn+"fail", 0,0),
            new Probe("helper-run", fn+"run", 1,23),
            new Probe("helper-run-missing", fn+"run_missing", 0,0),
            new Probe("helper-run-empty", fn+"run_empty", 0,0),
            new Probe("helper-fallthrough", fn+"fallthrough", DIRTY,DIRTY),
            new Probe("helper-return-fallthrough", fn+"return_fallthrough", 0,0),
            new Probe("helper-return-macro-error", fn+"return_macro_error", DIRTY,DIRTY),
            new Probe("helper-return-macro-no-source", fn+"return_macro_no_source", DIRTY,DIRTY),
            new Probe("helper-return-macro-missing-path", fn+"return_macro_missing_path", 0,0),
            new Probe("helper-return-silent", fn+"return_silent", DIRTY,DIRTY),
            new Probe("macro-read", fn+"read with "+storage+"ok", 1,23),
            new Probe("macro-read-missing", fn+"read with "+storage+"absent", 0,0),
            new Probe("macro-read-index-oob", fn+"read with "+storage+"oob", 0,0),
            new Probe("macro-set-change", fn+"write with "+storage+"ok", 1,1),
            new Probe("macro-set-unchanged", fn+"write with "+storage+"ok", 0,0),
            new Probe("macro-set-index-oob", fn+"write with "+storage+"oob", 0,0),
            new Probe("macro-no-compound", fn+"read with "+storage+"missing", 0,0),
            new Probe("macro-wrong-compound", fn+"read with "+storage+"n", 0,0),
            new Probe("macro-missing-field", fn+"read with "+storage+"empty", 0,0),
            new Probe("macro-invalid-expansion", fn+"read with "+storage+"bad", 0,0)
        );
        var mismatches = new ArrayList<String>();
        for (var c : cases) {
            mc.accept("scoreboard players set #s "+OBJ+" "+DIRTY);
            mc.accept("scoreboard players set #r "+OBJ+" "+DIRTY);
            mc.accept("execute store success score #s "+OBJ+" run execute store result score #r "+OBJ+" run "+c.command());
            int s=read(t,"#s"), r=read(t,"#r");
            System.out.println("ORIA_STORE "+c.label()+" success="+s+" result="+r);
            if (s!=c.success() || r!=c.result()) mismatches.add(c.label()+": "+s+"/"+r);
        }
        mc.accept("scoreboard players set #alias "+OBJ+" "+DIRTY);
        mc.accept("execute store success score #alias "+OBJ+" run execute store result score #alias "+OBJ+" run "+get+"n");
        int alias = read(t,"#alias");
        System.out.println("ORIA_STORE alias success-then-result="+alias);
        if (alias!=42) mismatches.add("alias: "+alias);
        for (var inner : List.of("macro_error", "empty", "fallthrough")) {
            mc.accept("scoreboard players set #inner_s "+OBJ+" "+DIRTY);
            mc.accept("scoreboard players set #inner_r "+OBJ+" "+DIRTY);
            mc.accept("scoreboard players set #s "+OBJ+" "+DIRTY);
            mc.accept("scoreboard players set #r "+OBJ+" "+DIRTY);
            mc.accept("execute store success score #s "+OBJ+" store result score #r "+OBJ+
                " run "+fn+"nested_"+inner);
            int s=read(t,"#s"), r=read(t,"#r"), is=read(t,"#inner_s"), ir=read(t,"#inner_r");
            System.out.println("ORIA_STORE nested-"+inner+" outer="+s+"/"+r+" inner="+is+"/"+ir);
            int outer=inner.equals("macro_error") ? DIRTY : 0;
            int local=inner.equals("macro_error") ? 0 : DIRTY;
            if (s!=outer || r!=outer || is!=local || ir!=local) mismatches.add("nested "+inner);
        }
        mc.accept("scoreboard players set #x "+OBJ+" 5");
        mc.accept("scoreboard players set #y "+OBJ+" 1");
        mc.accept("execute store result score #x "+OBJ+" as "+marker+" run scoreboard players operation #y "+OBJ+" += #x "+OBJ);
        int fork = read(t,"#x");
        System.out.println("ORIA_STORE fork-interleaved result="+fork);
        if (fork!=12) mismatches.add("fork interleaving: "+fork);
        mc.accept("kill "+marker);
        t.assertTrue(mismatches.isEmpty(), "native store receipts: "+mismatches);
    }
}
