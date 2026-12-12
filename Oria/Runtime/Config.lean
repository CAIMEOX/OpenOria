module

public import Oria.Datapack.Resource
public import Oria.Command.Argument
public import Oria.IR.DP121.Storage
public import Oria.Diagnostic

namespace Oria.Runtime

/-- One placement selects both the private code directory and its invocation storage. -/
public inductive Placement where
  | main
  | task
  | slot (index : Nat)
  deriving DecidableEq

/-- Identities shared by generated runtime code and the physical memory operations. -/
public structure Config where
  ns : Datapack.ResourceNamespace
  storage : ResourceId
  runtime : ResourceId
  objective : Command.Objective
  placement : Placement := .main
  directory : String := Datapack.internalDirectory #[]

/-- The subtree owned by one of a task pool's slots. -/
public def slotPath (index : Nat) : Nbt.Path :=
  ((Nbt.Path.key "tasks").field "slots").field s!"s{index}"

public def Placement.workspace (place : Placement) (storage : ResourceId) : Target.DP121.Workspace :=
  ⟨storage, match place with
    | .main => none
    | .task => some (.key "tasks")
    | .slot i => some (slotPath i)⟩

/-- The private storage used by physical memory helpers in this invocation. -/
public def Config.workspace (config : Config) : Target.DP121.Workspace :=
  config.placement.workspace config.runtime

/-- Resolve a compiler-generated relative path within the pack's own namespace. -/
public def functionId (ns : Datapack.ResourceNamespace) (directory : String)
    (place : Placement) (path : String) :
    Except Diagnostic Datapack.FunctionId := do
  let placed := match place with
    | .main => s!"{directory}/{path}"
    | .task => s!"{directory}/task/{path}"
    | .slot i => s!"{directory}/task/slot/{i}/{path}"
  let path ← (Datapack.ResourcePath.parse placed).mapError fun
    | .invalidResourceId value => .invalidResourceId value
  return .ofParts ns path

end Oria.Runtime
