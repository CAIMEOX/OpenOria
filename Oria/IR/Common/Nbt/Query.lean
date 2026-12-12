module

public import Oria.Command.Argument
public import Oria.IR.Common.Scope

namespace Oria.IR.Nbt

public abbrev V (as : List ObjTy) := Scope.Var Unit as

/-- A structured selection distinguishes static data from object operands. -/
public inductive Index (v : ObjTy → Type) where
  | «static» (value : Int32)
  | dynamic (value : v .i32)

/-- Only a compound may be substituted as a native list-element filter. -/
public inductive Filter (α : Type) where
  | «static» (pattern : Oria.Nbt.Value .compound)
  | dynamic (pattern : α)

public abbrev Query (v : ObjTy → Type) := Oria.Nbt.Path (Index v) (Filter (v (.nbt (some .compound))))

/-- Native receiver class determines its write quota. Context is indexed separately
from the operands so that abstracting them cannot change the source grade. -/
public inductive Target (v : ObjTy → Type) : ReqRow → Type where
  | storage (id : ResourceId) : Target v Req.none
  | entity (req : ReqRow) (argument : List (Oria.Command.Segment v)) : Target v req
  | block (req : ReqRow) (argument : List (Oria.Command.Segment v)) : Target v (Req.dimension ||| req)

namespace Target

public def cost {v r} : Target v r → Option Nat
  | .storage _ => some 1
  | .entity .. | .block .. => none

public def fragment {v r} : Target v r → Oria.Command.Fragment v
  | .storage id => .spaced [.token "storage", .token (.ofResourceId id)]
  | .entity req xs => .spaced [.token "entity", ⟨xs, req⟩]
  | .block req xs => .require Req.dimension <| .spaced [.token "block", ⟨xs, req⟩]

end Target

/-- Encode a path at its point of use. A selection attached to an existing base
needs a dot before its first field; a standalone command path does not. -/
public def Query.fragment {v} (q : Query v) (suffix : Bool := false) : Oria.Command.Fragment v :=
  let seg (dot : Bool) : Oria.Nbt.PathSegment (Index v) (Filter (v (.nbt (some .compound)))) → Oria.Command.Fragment v
    | .key k =>
      let key : Oria.Command.Fragment v := ⟨[.literal (.path (.key k.text))], Req.none⟩
      if dot then (Oria.Command.Fragment.token ".").append key else key
    | .index i => (Oria.Command.Fragment.token "[").append <| (match i with
        | .static n => Oria.Command.Fragment.i32 n | .dynamic x => .hole .i32 x).append (.token "]")
    | .all => .token "[]"
    | .matching f => (Oria.Command.Fragment.token "[").append <| (match f with
        | .static val => Oria.Command.Fragment.nbt val | .dynamic x => .hole .nativeNbt x).append (.token "]")
  q.tail.foldl (fun out s => out.append (seg true s)) (seg suffix q.head)

/-- An exact operand telescope together with an expression that can be embedded in any
larger scope. Zip combines two independent captures using the existing scope embeddings. -/
public structure Operands (v : ObjTy → Type) (F : List ObjTy → Type) where
  {types : List ObjTy}
  values : Args v types
  build : {as : List ObjTy} → Scope.Renaming Unit Unit types as → F as

namespace Operands
variable {v : ObjTy → Type} {F G H : List ObjTy → Type}

@[expose] public def fixed (x : ∀ {as}, F as) : Operands v F := ⟨.nil, fun _ => x⟩
@[expose] public def word {a} (x : v a) : Operands v (fun as => V as a) :=
  ⟨.cons x .nil, fun ρ => ρ .head⟩
@[expose] public def map (f : ∀ {as}, F as → G as) (p : Operands v F) : Operands v G :=
  ⟨p.values, fun ρ => f (p.build ρ)⟩
@[expose] public def zipWith (f : ∀ {as}, F as → G as → H as) (x : Operands v F) (y : Operands v G) : Operands v H :=
  ⟨x.values.append y.values, fun ρ => f (x.build (ρ.comp (.appendLeft Unit _ _))) (y.build (ρ.comp (.appendRight Unit _ _)))⟩
@[expose] public def list {α : Type} (f : α → Operands v F) (xs : List α) : Operands v (fun as => List (F as)) :=
  xs.foldr (fun x rest => zipWith (fun x xs => x :: xs) (f x) rest) (fixed [])
@[expose] public def option {α : Type} (f : α → Operands v F) : Option α → Operands v (fun as => Option (F as))
  | none => fixed none
  | some x => map some (f x)
@[expose] public def run (p : Operands v F) : (as : List ObjTy) × F as × Args v as :=
  ⟨_, p.build (.id Unit _), p.values⟩

end Operands

public abbrev QSeg (v : ObjTy → Type) := Oria.Nbt.PathSegment (Index v) (Filter (v (.nbt (some .compound))))

private def captureSeg {v} : QSeg v → Operands v (fun as => QSeg (V as))
  | .key key => .fixed (.key key)
  | .all => .fixed .all
  | .index (.static n) => .fixed (.index (.static n))
  | .index (.dynamic x) => .map (fun i => .index (.dynamic i)) (.word x)
  | .matching (.static val) => .fixed (.matching (.static val))
  | .matching (.dynamic x) => .map (fun i => .matching (.dynamic i)) (.word x)

public def Query.capture {v} (q : Query v) : Operands v (fun as => Query (V as)) :=
  .zipWith (fun h t => ⟨h, t⟩) (captureSeg q.head) (.list captureSeg q.tail)

private def capturePiece {v} : Oria.Command.Segment v → Operands v (fun as => Oria.Command.Segment (V as))
  | .token t => .fixed (.token t)
  | .space => .fixed .space
  | .i32 n => .fixed (.i32 n)
  | .literal l => .fixed (.literal l)
  | .hole c x => .map (fun i => .hole c i) (.word x)

public def Target.capture {v r} : Target v r → Operands v (fun as => Target (V as) r)
  | .storage id => .fixed (.storage id)
  | .entity req xs => .map (.entity req) (.list capturePiece xs)
  | .block req xs => .map (.block req) (.list capturePiece xs)

/-- Substitute physical or logical operands without losing receiver identity. -/
public def Target.map {v w r} (f : ∀ {a}, v a → w a) : Target v r → Target w r
  | .storage id => .storage id
  | .entity req xs => .entity req (xs.map (Oria.Command.Segment.map f))
  | .block req xs => .block req (xs.map (Oria.Command.Segment.map f))

public def Query.mapOperands {v w} (f : ∀ {a}, v a → w a) (q : Query v) : Query w :=
  q.bimap
    (fun | .static n => .static n | .dynamic x => .dynamic (f x))
    (fun | .static val => .static val | .dynamic x => .dynamic (f x))

end Oria.IR.Nbt
