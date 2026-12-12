execute if score #phase register_zero.oria matches 1.. run return fail
scoreboard objectives add register_zero.oria dummy
scoreboard players set #phase register_zero.oria 4
data modify storage register_zero:runtime "macro" set value {}
data remove storage register_zero:runtime "tasks"."slots"
execute if score #task.live register_zero.oria matches 1.. run scoreboard players set #task.live register_zero.oria 0
execute if score #task.phase register_zero.oria matches 1.. run function register_zero:zz_oria/load/retire-direct
scoreboard players set #phase register_zero.oria 0
