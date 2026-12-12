execute store success score #r1 acceptance.oria run execute store result score #r0 acceptance.oria run scoreboard players get #input acceptance.oria
execute unless score #r1 acceptance.oria matches 1 run return run function acceptance:zz_oria/m7/b4
data modify storage acceptance:runtime "draft" set value {"tag":1,"payload":[0]}
execute store result storage acceptance:runtime "draft"."payload"[0] int 1 run scoreboard players get #r0 acceptance.oria
data modify storage acceptance:runtime "arena" append from storage acceptance:runtime "draft"
scoreboard players add #heap_count acceptance.oria 1
scoreboard players set #r0 acceptance.oria 0
scoreboard players operation #r0 acceptance.oria -= #heap_count acceptance.oria
return run function acceptance:zz_oria/m7/b1
