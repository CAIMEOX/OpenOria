scoreboard players set #heap_index acceptance.oria -1
scoreboard players operation #heap_index acceptance.oria -= #r0 acceptance.oria
execute store result storage acceptance:runtime "heap_arg"."p0" int 1 run scoreboard players get #heap_index acceptance.oria
function acceptance:zz_oria/m7/b1/i0/read with storage acceptance:runtime "heap_arg"
execute if score #r1 acceptance.oria matches 1 run return run function acceptance:zz_oria/m7/b3
execute if score #r1 acceptance.oria matches 0 run return run function acceptance:zz_oria/m7/b1/e1
return fail
