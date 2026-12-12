module

public import Oria.Compiler.Lower.DP121.Stack
public import Oria.Compiler.Lower.DP121.Persistent.Runtime
public import Oria.Datapack.Spec

namespace Oria.Lower.DP121

open Oria.Datapack Oria.Target.DP121

public abbrev PackedFunction := (kind : FunctionKind) × FunctionDef kind

public structure Emitted where
  commands : List (Command .plain)
  helpers : List PackedFunction := []

public structure Config where
  resourceNamespace : ResourceNamespace
  objective : Oria.Command.Objective
  rootNames : Std.HashMap Lean.Name ResourceId := {}
  collectors : Array ((g : Grade) × PublicFunctionPath × IR.DeclRef ⟨[], .unit, g⟩) := #[]
  globals : Array IR.Nbt.GlobalDecl := #[]
  scores : Array IR.Score.Decl := #[]
  directory : String := Datapack.internalDirectory #[]
  registerBudget : Nat := 128
  sliceBudget : Nat := 20000
  taskSlots : Nat := 1
  placement : Oria.Runtime.Placement := .main

public def Config.function (config : Config) (path : String) :
    Except Diagnostic (FunctionRef .plain) := do
  return .ofId (← Oria.Runtime.functionId config.resourceNamespace config.directory config.placement path)

public def Config.workspace (config : Config) : Except Diagnostic Workspace := do
  let storage ← (ResourceId.parse (config.resourceNamespace.render ++ ":runtime")).mapError
    fun | .invalidResourceId value => .invalidResourceId value
  return config.placement.workspace storage

public def Config.memory (config : Config) : Except Diagnostic Oria.Runtime.Config := do
  let storage ← (ResourceId.parse (config.resourceNamespace.render ++ ":persistent")).mapError (fun
    | .invalidResourceId value => .invalidResourceId value)
  let workspace ← config.workspace
  pure ⟨config.resourceNamespace, storage, workspace.storage, config.objective, config.placement, config.directory⟩

/-- Resolve one table cell in the owning pack, also when emitting a task workspace. -/
@[expose] public def Config.cell (config : Config) (key : IR.Score.Key) : Score :=
  ⟨.managed config.resourceNamespace key, config.objective⟩

/-- Qualify a native global using its owning pack, independently of function placement. -/
public def Config.global (config : Config) (ref : IR.Nbt.GlobalRef) : Except Diagnostic StoragePath := do
  let storage ← (ResourceId.parse (config.resourceNamespace.render ++ ":" ++ ref.storage.render)).mapError
    (fun | .invalidResourceId value => .invalidResourceId value)
  pure ⟨storage, ref.path⟩

end Oria.Lower.DP121
