module

public import Oria.IR.Common.TypeFormat
public import Oria.IR.Common.Memory
public import Oria.Command.Execute
public import Oria.Command.Pretty
public import Init.Data.Format.Basic

namespace Oria

open Std Std.Format

/-- Format an execution scope with its source cardinality. -/
public def Execute.Scope.formatWith {v : ObjTy → Type} (value : ∀ {a}, v a → Format)
    (scope : Execute.Scope v) : Format :=
  (if scope.exactlyOne then ("single " : Format) else nil) ++ scope.fragment.formatWith value

private def nbtFragment {as : List ObjTy} (fragment : IR.Nbt.Fragment as) : Format :=
  fragment.formatWith (fun x => "$" ++ toString x.index.val)

private def nbtPath {as : List ObjTy} (path : IR.Nbt.Path (IR.Scope.Var Unit as .i32)) : Format :=
  group (join (path.segments.map fun
    | .key key => ("." : Format) ++ key.format
    | .index i => "[$" ++ toString i.index.val ++ "]"
    | .all => "[]"
    | .matching impossible => nomatch impossible) ++
    if path.check == .available then (" {present}" : Format) else nil)

private def nbtWrite {as : List ObjTy} : IR.Nbt.Write (IR.Nbt.V as) → Format
  | .literal value => value.2.formatSnbt
  | .i32 value => "$" ++ Std.format value.index.val
  | .snapshot value | .tagged value => "snapshot $" ++ Std.format value.index.val
  | .quoted xs => group ("quoted" ++ nest 2 (join (xs.map fun x => line ++ "$" ++ Std.format x.index.val)))

private def nbtModify (copying : Bool) : IR.Nbt.Modify → Format
  | .set => if copying then "nbt.copy " else "nbt.set "
  | .append => if copying then "nbt.appendFrom " else "nbt.append "
  | .prepend => if copying then "nbt.prependFrom " else "nbt.prepend "
  | .appendAll => "nbt.appendAll "

private def nbtSlice {as : List ObjTy} : Nbt.Slice (IR.Nbt.V as .i32) → Format
  | .all => "all"
  | .from lo => "[$" ++ Std.format lo.index.val ++ ", end)"
  | .between lo hi => "[$" ++ Std.format lo.index.val ++ ", $" ++ Std.format hi.index.val ++ ")"

private def nbtBase {as : List ObjTy} : IR.Nbt.Base as → Format
  | .arena root => "$" ++ toString root.index.val
  | .global ref => group ("storage " ++ ref.storage.render ++ nest 2 (line ++ ref.path.format))

private def nbtSource {as : List ObjTy} : IR.Nbt.Source as → Format
  | .external target path => group (nbtFragment target.fragment ++ nest 2
      (join (path.toList.map fun path => line ++ nbtFragment path.fragment)))
  | .value value path => group ("$" ++ toString value.index.val ++ nest 2
      (join (path.toList.map fun path => line ++ nbtFragment path.fragment)))
  | .reference base path => nbtBase base ++ nbtPath path

public def IR.MemoryOp.format {g : Grade} {as : List ObjTy} {a : ObjTy} : IR.MemoryOp g as a → Format
  | .nbt op => match op with
      | .newRef _ value => "nbt.alloc " ++ value.2.formatSnbt
      | .inspectRef base path true => "nbt.readI32 " ++ nbtBase base ++ nbtPath path
      | .inspectRef base path false => "nbt.length " ++ nbtBase base ++ nbtPath path
      | .inspectValue v path numeric => (if numeric then "nbt.number $" else "nbt.measure $") ++ Std.format v.index.val ++
          (path.map (fun q => nbtFragment (q.fragment true))).getD nil
      | .queryRef base path q => "nbt.query " ++ nbtBase base ++ nbtPath path ++ nbtFragment (q.fragment true)
      | .putRef base path value mode => group
          (nbtModify false mode ++ nbtBase base ++ nbtPath path ++
            nest 2 (line ++ nbtWrite value))
      | .removeRef base path i => "nbt.remove " ++ nbtBase base ++ nbtPath path ++ "[$" ++ Std.format i.index.val ++ "]"
      | .sliceRef a dst b src range => group ("nbt.sliceString " ++ nbtBase a ++ nbtPath dst ++ nest 2
          (line ++ nbtBase b ++ nbtPath src ++ line ++ nbtSlice range))
      | .copyRef a dst b src mode => group (nbtModify true mode ++ nbtBase a ++ nbtPath dst ++ nest 2 (line ++ nbtBase b ++ nbtPath src))
      | .exportRef _ _ target path => "nbt.export " ++ nbtFragment target.fragment ++ " " ++ nbtFragment path.fragment
      | .literal value => "nbt.literal " ++ value.formatSnbt
      | .integer => "nbt.integer"
      | .forget => "nbt.forget"
      | .read .one source => "nbt.readOne " ++ nbtSource source
      | .read .all source => "nbt.readAll " ++ nbtSource source
      | .write target path value => group ("nbt.write " ++ nbtFragment target.fragment ++
          nest 2 (line ++ nbtFragment path.fragment ++ line ++ "$" ++ toString value.index.val))
  | .persist => "persist"
  | .scoreRead slot => "score.read " ++ slot.key.format
  | .scoreWrite slot => "score.write " ++ slot.key.format
  | .rootGet ref => "root.get " ++ ref.name.toString
  | .rootSet ref => "root.set " ++ ref.name.toString
  | .refNew => "ref.new"
  | .refGet => "ref.get"
  | .refSet => "ref.set"

end Oria
