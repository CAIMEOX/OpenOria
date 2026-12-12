execute if score #phase acceptance.oria matches 1.. run return fail
scoreboard players set #phase acceptance.oria 1
function acceptance:zz_oria/m12/b0
data modify storage acceptance:runtime "macro" set value {}
scoreboard players set #phase acceptance.oria 0
return 0
