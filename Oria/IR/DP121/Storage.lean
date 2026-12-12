module

public import Oria.Nbt.Basic
public import Oria.Datapack.ResourceId

namespace Oria.Target.DP121

/-- A Minecraft command-storage resource and a path within its NBT contents. -/
public structure StoragePath where
  storage : Oria.ResourceId
  path : Nbt.Path
  deriving BEq, DecidableEq, Repr

/-- Invocation storage at the resource root or inside one statically addressed slot. -/
public structure Workspace where
  storage : Oria.ResourceId
  base : Option Nbt.Path := none

/-- Resolve a private field against the workspace's fixed base. -/
public def Workspace.field (w : Workspace) (key : String) : StoragePath :=
  ⟨w.storage, w.base.elim (Nbt.Path.key key) (·.field key)⟩

end Oria.Target.DP121
