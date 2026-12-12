execute if score #phase acceptance.oria matches 1.. run return fail
scoreboard objectives add acceptance.oria dummy
scoreboard players set #phase acceptance.oria 4
data modify storage acceptance:runtime "macro" set value {}
data remove storage acceptance:runtime "tasks"."slots"
execute if score #task.live acceptance.oria matches 1.. run scoreboard players set #task.live acceptance.oria 0
execute if score #task.phase acceptance.oria matches 1.. run function acceptance:zz_oria/load/retire-direct
scoreboard players set #phase acceptance.oria 0
function acceptance:zz_oria/hook/6
function acceptance:zz_oria/hook/7
function acceptance:zz_oria/hook/7
function acceptance:zz_oria/hook/9
