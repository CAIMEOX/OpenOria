module

public import Oria.Language.Builder
import all Oria.Language.Builder

namespace Oria.Nbt

open Oria.IR

/-- Materialize a host NBT value without converting it through a numeric register. -/
public def literal {t : Tag} (value : Value t) : Prog .pure (Data (some t)) :=
  perform (.memory (.nbt (.literal value)) .nil)

public def ofI32 (value : Val Int32) : Prog .pure (Data (some .int)) :=
  perform (.memory (.nbt .integer) (.cons (reveal value) .nil))

/-- Forget static tag knowledge while sharing the same immutable value. -/
public def forget {t : Option Tag} {r : Region} (value : Val (Data t) r) : Prog .pure Data r :=
  perform (.memory (.nbt (.forget (t := t))) (.cons (reveal value) .nil))

/-- Use Minecraft's native function-macro serialization. Strings expand as raw text;
numeric formatting follows the server, while collections and compounds expand as SNBT.
Use native value copying when the tag and exact numeric contents must be preserved. -/
@[expose] public def native {t : Option Tag} {r : Region} (value : Val (Data t) r) : Command.Fragment EncodedVal :=
  .hole (.nativeNbt (t := t)) (value : EncodedVal (.nbt t))

private def readExternal {r} (mode : IR.Nbt.ReadMode) (target : IR.Nbt.Target EncodedVal r)
    (path : Option (IR.Nbt.Query EncodedVal)) : Prog (IR.Nbt.externalGrade r) (Data mode.tag) :=
  let root := target.capture
  let query := IR.Nbt.Operands.option IR.Nbt.Query.capture path
  let vals := root.values.append query.values
  let t := root.build (.appendLeft Unit _ _)
  let p := query.build (.appendRight Unit _ _)
  perform (.memory (.nbt (.read mode (.external t p))) (vals.map revealEncoded))

private def readValue {t : Option Tag} {r : Region} (mode : IR.Nbt.ReadMode) (value : Val (Data t) r)
    (path : Option (IR.Nbt.Query EncodedVal)) : Prog .failure (Data mode.tag) :=
  let p := IR.Nbt.Operands.option IR.Nbt.Query.capture path
  let suffix := p.build ((Scope.Renaming.id Unit p.types).weaken (ObjTy.nbt t))
  perform (.memory (.nbt (.read mode (.value (t := t) (.head (Γ := p.types)) suffix))) (.cons (reveal value) (p.values.map revealEncoded)))

@[inline] private def measureValue {t : Option Tag} {r : Region} (value : Val (Data t) r)
    (path : Option (IR.Nbt.Query EncodedVal)) (numeric : Bool) : Prog .failure Int32 :=
  let p := IR.Nbt.Operands.option IR.Nbt.Query.capture path
  let suffix := p.build ((Scope.Renaming.id Unit p.types).weaken (ObjTy.nbt t))
  perform (.memory (.nbt (.inspectValue (t := t) (.head (Γ := p.types)) suffix numeric)) (.cons (reveal value) (p.values.map revealEncoded)))

/-- Native scale-one conversion of a numeric root; reads the pointed-to value directly. -/
public def toI32 {t : Option Tag} {r : Region} (value : Val (Data t) r) : Prog .failure Int32 :=
  measureValue value none true

private def writeExternal {t : Option Tag} {r : Region} {req} (target : IR.Nbt.Target EncodedVal req)
    (path : IR.Nbt.Query EncodedVal) (value : Val (Data t) r) : Prog (IR.Nbt.externalGrade req) Int32 :=
  let write : IR.Nbt.Operands EncodedVal (fun as => IR.Nbt.Target (IR.Nbt.V as) req × IR.Nbt.Query (IR.Nbt.V as)) := IR.Nbt.Operands.zipWith (fun t p => (t,p)) target.capture path.capture
  let (tgt, suffix) := write.build ((Scope.Renaming.id Unit write.types).weaken (ObjTy.nbt t))
  perform (.memory (.nbt (.write (t := t) tgt suffix (.head (Γ := write.types)))) (.cons (reveal value) (write.values.map revealEncoded)))

end Oria.Nbt
