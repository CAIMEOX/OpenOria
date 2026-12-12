function acceptance:zz_oria/m7/b0
scoreboard players operation #r0 acceptance.oria = #ret0 acceptance.oria
data modify storage acceptance:runtime "macro"."p0" set compute default integer {"type":"minecraft:score","target":{"type":"minecraft:fixed","name":"#r0"},"score":"acceptance.oria"}
function acceptance:zz_oria/m6/b0/i1/macro with storage acceptance:runtime "macro"
return 0
