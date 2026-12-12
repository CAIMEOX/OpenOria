execute if score #phase register_test.oria matches 1.. run return fail
scoreboard players set #phase register_test.oria 1
function register_test:zz_oria/m7/b0
data modify storage register_test:runtime "macro" set value {}
scoreboard players set #phase register_test.oria 0
return 0
