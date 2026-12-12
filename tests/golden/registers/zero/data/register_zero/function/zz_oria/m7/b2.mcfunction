data modify storage register_zero:runtime "macro"."p0" set from storage register_zero:runtime "stack"[-1]."locals"[0]
function register_zero:zz_oria/m7/b2/i0/macro with storage register_zero:runtime "macro"
execute store success score #s2 register_zero.oria run execute store result score #s3 register_zero.oria run scoreboard players get #zero register_test.oria
execute store result storage register_zero:runtime "stack"[-1]."locals"[1] int 1 run scoreboard players get #s2 register_zero.oria
execute store result storage register_zero:runtime "stack"[-1]."locals"[0] int 1 run scoreboard players get #s3 register_zero.oria
execute store result score #s0 register_zero.oria run data get storage register_zero:runtime "stack"[-1]."locals"[1]
execute if score #s0 register_zero.oria matches 1 run return run function register_zero:zz_oria/m7/b3
data modify storage register_zero:runtime "stack"[-1]."locals"[0] set value -23
return run function register_zero:zz_oria/m7/b3
