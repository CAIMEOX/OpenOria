execute if score #phase register_test.oria matches 1.. run return fail
scoreboard objectives add register_test.oria dummy
scoreboard players set #phase register_test.oria 4
data modify storage register_test:runtime "macro" set value {}
data remove storage register_test:runtime "tasks"."slots"
execute if score #task.live register_test.oria matches 1.. run scoreboard players set #task.live register_test.oria 0
execute if score #task.phase register_test.oria matches 1.. run function register_test:zz_oria/load/retire-direct
scoreboard players set #phase register_test.oria 0
