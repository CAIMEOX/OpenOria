$scoreboard players set #r0 $(ns).oria $(dirty)
$scoreboard players set #r1 $(ns).oria $(dirty)
$scoreboard players set #s2 $(ns).oria $(dirty)
$scoreboard players set #s3 $(ns).oria $(dirty)
scoreboard players set #quiet register_test.oria 777
scoreboard players set #missing register_test.oria 777
scoreboard players set #read register_test.oria 777
scoreboard players set #zero register_test.oria 0
data remove storage oria_test:receipts missing
$function $(ns):receipts
execute unless score #quiet register_test.oria matches -17 run scoreboard players set #ok oria.test 0
execute unless score #missing register_test.oria matches -19 run scoreboard players set #ok oria.test 0
execute unless score #read register_test.oria matches 0 run scoreboard players set #ok oria.test 0
