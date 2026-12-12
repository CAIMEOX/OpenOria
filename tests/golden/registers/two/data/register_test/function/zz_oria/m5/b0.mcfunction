scoreboard players operation #r1 register_test.oria = #r0 register_test.oria
scoreboard players add #r1 register_test.oria 5
scoreboard players add #r0 register_test.oria 1
data modify storage register_test:runtime "stack" append value {"locals":[],"saved":[0],"result":[]}
execute store result storage register_test:runtime "stack"[-1]."saved"[0] int 1 run scoreboard players get #r1 register_test.oria
function register_test:zz_oria/m6/b0
execute store result score #r1 register_test.oria run data get storage register_test:runtime "stack"[-1]."saved"[0]
scoreboard players operation #r0 register_test.oria = #ret0 register_test.oria
data remove storage register_test:runtime "stack"[-1]
scoreboard players operation #r1 register_test.oria += #r0 register_test.oria
scoreboard players operation #ret0 register_test.oria = #r1 register_test.oria
return 0
