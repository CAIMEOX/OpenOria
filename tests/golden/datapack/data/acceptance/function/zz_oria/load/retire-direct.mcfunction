data remove storage acceptance:runtime "tasks"."arena"
data remove storage acceptance:runtime "tasks"."draft"
data remove storage acceptance:runtime "tasks"."heap_arg"
data remove storage acceptance:runtime "tasks"."nbt_input"
data modify storage acceptance:runtime "tasks"."macro" set value {}
data remove storage acceptance:runtime "tasks"."stack"
data remove storage acceptance:runtime "tasks"."results"
data remove storage acceptance:runtime "tasks"."cursor"
data remove storage acceptance:runtime "tasks"."memory_arg"
data remove storage acceptance:runtime "tasks"."memory_object"
data remove storage acceptance:runtime "tasks"."memory_draft"
data remove storage acceptance:runtime "tasks"."memory_value"
data remove storage acceptance:runtime "tasks"."memo"
data remove storage acceptance:runtime "tasks"."memo_entry"
data remove storage acceptance:runtime "tasks"."promotion"
data remove storage acceptance:runtime "tasks"."promote_frame"
data remove storage acceptance:runtime "tasks"."memory_next"
data remove storage acceptance:runtime "tasks"."macro"
scoreboard players set #task.status acceptance.oria 0
scoreboard players set #task.owner acceptance.oria 0
scoreboard players set #task.slices acceptance.oria 0
scoreboard players set #task.parks acceptance.oria 0
scoreboard players set #task.phase acceptance.oria 0
return 0
