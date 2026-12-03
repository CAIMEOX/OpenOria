execute store result storage register_test:runtime "macro"."p0" int 1 run scoreboard players get #r0 register_test.oria
function register_test:__oria/m6/b1/i0/macro with storage register_test:runtime "macro"
execute store success score #r1 register_test.oria run execute store result score #r0 register_test.oria run data get storage oria_test:receipts "missing"
execute if score #r1 register_test.oria matches 1 run return run function register_test:__oria/m6/b2
scoreboard players set #r0 register_test.oria -19
return run function register_test:__oria/m6/b2
