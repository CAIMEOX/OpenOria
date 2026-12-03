module

public import Oria.IR.Common.TypeFormat
public import Oria.IR.Common.Memory
public import Oria.Command.Pretty
public import Init.Data.Format.Basic

namespace Oria

open Std Std.Format

private def nbtFragment {as : List ObjTy} (fragment : IR.Nbt.Fragment as) : Format :=
  fragment.formatWith (fun x => "$" ++ toString x.index.val)

private def nbtPath {as : List ObjTy} (path : IR.Nbt.Path (IR.Scope.Var Unit as .i32)) : Format :=
  group (join (path.segments.map fun
    | .key key => ("." : Format) ++ key.format
    | .index i => "[$" ++ toString i.index.val ++ "]"
    | .all => "[]"
    | .matching impossible => nomatch impossible) ++
    if path.check == .available then (" {present}" : Format) else nil)

private def nbtWrite {as : List ObjTy} : IR.Nbt.Write (IR.Scope.Var Unit as .i32) → Format
  | .literal value => value.2.formatSnbt
  | .i32 value => "$" ++ toString value.index.val

private def nbtBase {as : List ObjTy} : IR.Nbt.Base as → Format
  | .arena root => "$" ++ toString root.index.val
  | .global ref => group ("storage " ++ ref.storage.render ++ nest 2 (line ++ ref.path.format))

private def nbtSource {as : List ObjTy} : IR.Nbt.Source as → Format
  | .external target path => group (nbtFragment target ++ nest 2
      (join (path.toList.map fun path => line ++ nbtFragment path)))
  | .value value path => group ("$" ++ toString value.index.val ++ nest 2
      (join (path.toList.map fun path => line ++ nbtFragment path)))
  | .reference base path => nbtBase base ++ nbtPath path

public def IR.MemoryOp.format {g : Grade} {as : List ObjTy} {a : ObjTy} : IR.MemoryOp g as a → Format
  | .nbt op => match op with
      | .newRef _ value => "nbt.alloc " ++ value.2.formatSnbt
      | .inspectRef base path true => "nbt.readI32 " ++ nbtBase base ++ nbtPath path
      | .inspectRef base path false => "nbt.length " ++ nbtBase base ++ nbtPath path
      | .inspectValue _ path _ => "nbt.measure " ++ nbtFragment path
      | .putRef base path value isAppend => group
          ((if isAppend then "nbt.append " else "nbt.set ") ++ nbtBase base ++ nbtPath path ++
            nest 2 (line ++ nbtWrite value))
      | .clearRef base path => "nbt.clear " ++ nbtBase base ++ nbtPath path
      | .copyRef a dst b src _ => "nbt.copy " ++ nbtBase a ++ nbtPath dst ++ " " ++ nbtBase b ++ nbtPath src
      | .exportRef _ _ target path => "nbt.export " ++ nbtFragment target.fragment ++ " " ++ nbtFragment path
      | .literal value => "nbt.literal " ++ value.formatSnbt
      | .integer => "nbt.integer"
      | .forget => "nbt.forget"
      | .number => "nbt.number"
      | .read .one source => "nbt.readOne " ++ nbtSource source
      | .read .all source => "nbt.readAll " ++ nbtSource source
      | .write target path value => group ("nbt.write " ++ nbtFragment target.fragment ++
          nest 2 (line ++ nbtFragment path ++ line ++ "$" ++ toString value.index.val))
  | .persist => "persist"
  | .scoreRead slot => "score.read " ++ slot.key.format
  | .scoreWrite slot => "score.write " ++ slot.key.format
  | .rootGet ref => "root.get " ++ ref.name.toString
  | .rootSet ref => "root.set " ++ ref.name.toString
  | .refNew => "ref.new"
  | .refGet => "ref.get"
  | .refSet => "ref.set"

end Oria
