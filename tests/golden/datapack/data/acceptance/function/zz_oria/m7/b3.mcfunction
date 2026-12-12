scoreboard players set #heap_index acceptance.oria -1
scoreboard players operation #heap_index acceptance.oria -= #r0 acceptance.oria
execute store result storage acceptance:runtime "heap_arg"."p0" int 1 run scoreboard players get #heap_index acceptance.oria
function acceptance:zz_oria/m7/b3/i0/read with storage acceptance:runtime "heap_arg"
scoreboard players add #r0 acceptance.oria 41
return run function acceptance:zz_oria/m7/b2
