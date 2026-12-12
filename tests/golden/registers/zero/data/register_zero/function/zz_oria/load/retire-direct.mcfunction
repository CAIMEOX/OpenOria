data remove storage register_zero:runtime "tasks"."arena"
data remove storage register_zero:runtime "tasks"."draft"
data remove storage register_zero:runtime "tasks"."heap_arg"
data remove storage register_zero:runtime "tasks"."nbt_input"
data modify storage register_zero:runtime "tasks"."macro" set value {}
data remove storage register_zero:runtime "tasks"."stack"
data remove storage register_zero:runtime "tasks"."results"
data remove storage register_zero:runtime "tasks"."cursor"
data remove storage register_zero:runtime "tasks"."memory_arg"
data remove storage register_zero:runtime "tasks"."memory_object"
data remove storage register_zero:runtime "tasks"."memory_draft"
data remove storage register_zero:runtime "tasks"."memory_value"
data remove storage register_zero:runtime "tasks"."memo"
data remove storage register_zero:runtime "tasks"."memo_entry"
data remove storage register_zero:runtime "tasks"."promotion"
data remove storage register_zero:runtime "tasks"."promote_frame"
data remove storage register_zero:runtime "tasks"."memory_next"
data remove storage register_zero:runtime "tasks"."macro"
scoreboard players set #task.status register_zero.oria 0
scoreboard players set #task.owner register_zero.oria 0
scoreboard players set #task.slices register_zero.oria 0
scoreboard players set #task.parks register_zero.oria 0
scoreboard players set #task.phase register_zero.oria 0
return 0
