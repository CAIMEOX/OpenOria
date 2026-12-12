data remove storage register_test:runtime "tasks"."arena"
data remove storage register_test:runtime "tasks"."draft"
data remove storage register_test:runtime "tasks"."heap_arg"
data remove storage register_test:runtime "tasks"."nbt_input"
data modify storage register_test:runtime "tasks"."macro" set value {}
data remove storage register_test:runtime "tasks"."stack"
data remove storage register_test:runtime "tasks"."results"
data remove storage register_test:runtime "tasks"."cursor"
data remove storage register_test:runtime "tasks"."memory_arg"
data remove storage register_test:runtime "tasks"."memory_object"
data remove storage register_test:runtime "tasks"."memory_draft"
data remove storage register_test:runtime "tasks"."memory_value"
data remove storage register_test:runtime "tasks"."memo"
data remove storage register_test:runtime "tasks"."memo_entry"
data remove storage register_test:runtime "tasks"."promotion"
data remove storage register_test:runtime "tasks"."promote_frame"
data remove storage register_test:runtime "tasks"."memory_next"
data remove storage register_test:runtime "tasks"."macro"
scoreboard players set #task.status register_test.oria 0
scoreboard players set #task.owner register_test.oria 0
scoreboard players set #task.slices register_test.oria 0
scoreboard players set #task.parks register_test.oria 0
scoreboard players set #task.phase register_test.oria 0
return 0
