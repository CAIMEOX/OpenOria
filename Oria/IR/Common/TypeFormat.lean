module

public import Oria.IR.Common.Signature
public import Oria.Effect.Labels
public import Oria.Nbt.DecodeFormat
public import Init.Data.Format.Basic

namespace Oria

open Std Std.Format

private def applied (name : String) (args : List Format) : Format :=
  if args.isEmpty then name
  else group (name ++ "[" ++ nest 2 (joinSep args ("," ++ line)) ++ "]")

mutual
  private def formatType : ObjTy → Format
    | .unit => "Unit"
    | .bool => "Bool"
    | .i32 => "I32"
    | .nbt none => "Nbt"
    | .nbt (some t) => applied "Nbt" [t.format]
    | .snapshot s => applied "Snapshot" [s.format]
    | .nbtRef s => applied "NbtRef" [s.format]
    | .option a => applied "Option" [formatType a]
    | .ref a => applied "Ref" [formatType a]
    | .data id => formatId id
  termination_by a => sizeOf a

  private def formatId : TypeId → Format
    | ⟨name, args⟩ => applied name.toString (formatTypes args)
  termination_by id => sizeOf id

  private def formatTypes : List ObjTy → List Format
    | [] => []
    | a :: as => formatType a :: formatTypes as
  termination_by as => sizeOf as
end

public def ObjTy.format (a : ObjTy) : Format := private_decl% formatType a

/-- Nominal source type and its type arguments. -/
public def TypeId.format (id : TypeId) : Format := private_decl% formatId id

/-- Function arguments, result and required grade, in source order. -/
public def Signature.format (sig : Signature) : Format :=
  group ("(" ++ nest 2 (joinSep (sig.args.map ObjTy.format) ("," ++ line)) ++ ")" ++
    nest 2 (line ++ "→ " ++ sig.result.format ++ line ++ sig.grade.format))

end Oria
