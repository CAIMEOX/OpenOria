module

public import Oria.Datapack.Resource
public import Oria.Effect.Labels
public import Init.Data.Format.Basic

set_option doc.verso true
set_option linter.missingDocs true

namespace Oria.Score

/-- The lifetime contract of a table in the pack's owned scoreboard. -/
public inductive Access where
  | mutable
  | constant
  deriving BEq, DecidableEq, Repr

/-- Reading a mutable word observes scoreboard state; a declared constant denotes its initializer. -/
@[expose] public def readGrade : Access → Grade
  | .mutable => ⟨Req.none, Eff.scoreboardRead⟩
  | .constant => .pure

/-- Replacing an initialized score is a total scoreboard effect. -/
@[expose] public def writeGrade : Grade := ⟨Req.none, Eff.scoreboardWrite⟩

end Oria.Score

namespace Oria.IR.Score

/-- Nominal registration with a fixed width and its load-time seed. -/
public structure Decl where
  name : Datapack.ResourcePath
  access : Oria.Score.Access
  initial : Array Int32
  deriving BEq, DecidableEq, Repr

/-- Logical table names reserve the compiler's resource subtree and internal holder families. -/
public def Decl.reserved (d : Decl) : Bool :=
  let s := d.name.render
  let register := ["r", "s", "ret"].any fun p => s.startsWith p && (s.drop p.length).toString.toNat?.isSome
  decide d.name.Internal || register || ["phase", "ready", "panic"].contains s ||
    ["c.", "g.", "task.", "nbt_", "heap_"].any (s.startsWith ·)

/-- Pack-relative identity of one scalar cell, shared by alias and frame reasoning. -/
public structure Key where
  name : Datapack.ResourcePath
  index : Nat
  deriving BEq, DecidableEq, Hashable, Repr

/-- Logical score address displayed in IR documents and diagnostics. -/
public def Key.format (key : Key) : Std.Format := key.name.render ++ "[" ++ Std.format key.index ++ "]"

/-- An operand with a statically valid index and an access contract. -/
public structure Slot (mode : Oria.Score.Access) where
  name : Datapack.ResourcePath
  initial : Array Int32
  index : Fin initial.size
  deriving DecidableEq, Repr

/-- The identity used for reads, writes and non-aliasing. -/
@[expose] public def Slot.key {m} (s : Slot m) : Key := ⟨s.name, s.index.val⟩

/-- Declaration required by a reachable reference. -/
@[expose] public def Slot.decl {m} (s : Slot m) : Decl := ⟨s.name, m, s.initial⟩

/-- The word installed at the indexed location on initialization. -/
@[expose] public def Slot.value {m} (s : Slot m) : Int32 := s.initial[s.index]

end Oria.IR.Score
