module

public import Oria.Nbt.Description
public import Oria.IR.Common.Nbt.Query

namespace Oria.IR.Nbt

/-- Whether native selection existence must be checked at this operation. -/
public inductive Check where
  | required
  | available
  deriving BEq, DecidableEq, Repr

/-- An owned-document selection, retained from typed access construction through target lowering.
`available` records presence established by a dominating successful operation. -/
public structure Path (i : Type) where
  segments : List (Oria.Nbt.PathSegment i)
  schema : Oria.Nbt.Schema
  check : Check

/-- Native selections start with required checks. Memory analysis may establish their
presence within a scope that contains no interfering native mutations. -/
@[expose] public def Path.ofSegments {i : Type} (schema : Oria.Nbt.Schema)
    (segments : List (Oria.Nbt.PathSegment i)) : Path i :=
  ⟨segments, schema, .required⟩

@[expose] public def Path.map {i j : Type} (f : i → j) (path : Path i) : Path j :=
  ⟨path.segments.map (·.map f), path.schema, path.check⟩

@[simp] public theorem Path.map_id {i : Type} (path : Path i) : path.map id = path := by
  cases path
  simp [map]

@[simp] public theorem Path.map_comp {i j k : Type} (f : i → j) (g : j → k) (path : Path i) :
    (path.map f).map g = path.map (g ∘ f) := by
  simp only [map, List.map_map, Function.comp_def, Oria.Nbt.PathSegment.map_comp]

/-- A native write retains its static NBT value or scalar operand until target encoding. -/
public inductive Write (v : ObjTy → Type) where
  | literal : Oria.Nbt.Any → Write v
  | i32 : v .i32 → Write v
  | snapshot {s : Oria.Nbt.Schema} : v (.snapshot s) → Write v
  | tagged {t : Oria.Nbt.Tag} : v (.nbt (some t)) → Write v
  | quoted : List (v (.nbt (some .string))) → Write v

@[expose] public def Write.map {v w} (f : ∀ {a}, v a → w a) : Write v → Write w
  | .literal value => .literal value
  | .i32 value => .i32 (f value)
  | .snapshot value => .snapshot (f value)
  | .tagged value => .tagged (f value)
  | .quoted pieces => .quoted (pieces.map f)

/-- Capture path indices in the operation's typed operand telescope. -/
public def abstractPath {v : ObjTy → Type} (path : Path (v .i32)) :
    (as : List ObjTy) × Path (Scope.Var Unit as .i32) × Args v as :=
  let ⟨as, segments, values⟩ := go path.segments
  ⟨as, ⟨segments, path.schema, path.check⟩, values⟩
where
  go : List (Oria.Nbt.PathSegment (v .i32)) →
      (as : List ObjTy) × List (Oria.Nbt.PathSegment (Scope.Var Unit as .i32)) × Args v as
    | [] => ⟨[], [], .nil⟩
    | .key key :: rest => let ⟨as, rest, values⟩ := go rest; ⟨as, .key key :: rest, values⟩
    | .all :: rest => let ⟨as, rest, values⟩ := go rest; ⟨as, .all :: rest, values⟩
    | .matching impossible :: _ => nomatch impossible
    | .index value :: rest =>
        let ⟨as, rest, values⟩ := go rest
        ⟨.i32 :: as, .index .head :: rest.map (·.map (fun x => x.weaken .i32)),
          .cons value values⟩

/-- A root selection captures no dynamic operands. -/
@[simp] public theorem abstractPath_nil {v : ObjTy → Type} (s : Oria.Nbt.Schema) :
    abstractPath (v := v) (Path.ofSegments s []) = ⟨[], Path.ofSegments s [], .nil⟩ :=
  private_decl% rfl

private theorem abstractSegments_restore {v : ObjTy → Type}
    (segments : List (Oria.Nbt.PathSegment (v .i32))) :
    let ⟨_, body, values⟩ := abstractPath.go segments
    body.map (·.map (fun x => x.lookup values)) = segments := by
  induction segments with
  | nil => rfl
  | cons segment rest ih =>
      cases segment with
      | matching impossible => nomatch impossible
      | key key | all | index value =>
          simp only [abstractPath.go]
          generalize eq : abstractPath.go rest = out at *
          obtain ⟨as, body, values⟩ := out
          dsimp only at ih ⊢
          simp only [List.map_cons]
          congr 1 <;> first
          | (simp only [Oria.Nbt.PathSegment.map, Oria.Nbt.PathSegment.bimap, Scope.Var.lookup_head]; done)
          | simpa only [List.map_map, Function.comp_def, Oria.Nbt.PathSegment.map_comp,
              Scope.Var.lookup_weaken] using ih

/-- Restoring the captured operands preserves the complete semantic selection. -/
public theorem abstractPath_restore {v : ObjTy → Type} (path : Path (v .i32)) :
    let ⟨_, body, values⟩ := abstractPath path
    body.map (fun x => x.lookup values) = path := by
  cases path with
  | mk segments schema check =>
      have h := abstractSegments_restore segments
      simp only [abstractPath, Path.map]
      generalize eq : abstractPath.go segments = out at *
      obtain ⟨as, body, values⟩ := out
      simpa only using congrArg (fun segments => (⟨segments, schema, check⟩ : Path (v .i32))) h

/-- Capture dynamic scalar, snapshot or pre-escaped string operands. Static trees
remain in the operation and occupy no operand slots. -/
@[expose] public def abstractWrite {v : ObjTy → Type} : Write v →
    (as : List ObjTy) × Write (V as) × Args v as
  | .literal val => ⟨[], .literal val, .nil⟩
  | .i32 x => ⟨[.i32], .i32 .head, .cons x .nil⟩
  | .snapshot (s := s) x => ⟨[.snapshot s], .snapshot .head, .cons x .nil⟩
  | .tagged (t := t) x => ⟨[.nbt (some t)], .tagged .head, .cons x .nil⟩
  | .quoted xs => (Operands.map (fun vs => Write.quoted vs) (Operands.list (fun x => Operands.word x) xs)).run

@[expose] public def abstractSlice {v : ObjTy → Type} : Oria.Nbt.Slice (v .i32) → (as : List ObjTy) × Oria.Nbt.Slice (V as .i32) × Args v as
  | .all => ⟨[], .all, .nil⟩
  | .from x => ⟨[.i32], .from .head, .cons x .nil⟩
  | .between x y => ⟨[.i32,.i32], .between .head (Scope.Var.head.weaken (ObjTy.i32)), .cons x (.cons y .nil)⟩

end Oria.IR.Nbt
