execute store success score #r1 acceptance.oria run execute store result score #r0 acceptance.oria run scoreboard players get #input acceptance.oria
execute unless score #r1 acceptance.oria matches 1 run return run function acceptance:zz_oria/m8/b1
data modify storage acceptance:runtime "macro"."p0" set compute default integer {"type":"minecraft:score","target":{"type":"minecraft:fixed","name":"#r0"},"score":"acceptance.oria"}
function acceptance:zz_oria/m11/b1/i0/macro with storage acceptance:runtime "macro"
return 0
