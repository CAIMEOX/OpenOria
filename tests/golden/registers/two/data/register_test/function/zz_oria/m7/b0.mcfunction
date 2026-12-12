scoreboard players set #r1 register_test.oria 0
scoreboard players set #r0 register_test.oria 0
execute store success score #r1 register_test.oria run execute store result score #r0 register_test.oria run function oria_test:receipt_fallthrough
execute if score #r1 register_test.oria matches 1 run return run function register_test:zz_oria/m7/b1
scoreboard players set #r0 register_test.oria -17
return run function register_test:zz_oria/m7/b1
