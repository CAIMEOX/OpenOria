module

public import Oria.Effect.Grade
public import Init.Data.Format.Basic

namespace Oria

namespace Req

@[expose] public def none : ReqRow := 0#8
@[expose] public def executor : ReqRow := 1#8
@[expose] public def position : ReqRow := 2#8
@[expose] public def rotation : ReqRow := 4#8
@[expose] public def dimension : ReqRow := 8#8
@[expose] public def anchor : ReqRow := 16#8
@[expose] public def all : ReqRow := 31#8
@[expose] public def server : ReqRow := 30#8

end Req

namespace Eff

@[expose] public def failure : EffRow := Grade.failure.eff
@[expose] public def suspend : EffRow := Grade.suspension.eff

@[expose] public def none : EffRow := 0#16
@[expose] public def world : EffRow := 1#16
@[expose] public def scoreboardRead : EffRow := 2#16
@[expose] public def scoreboardWrite : EffRow := 4#16
@[expose] public def persistentRead : EffRow := 8#16
@[expose] public def persistentWrite : EffRow := 16#16
@[expose] public def persistentAlloc : EffRow := 32#16
@[expose] public def random : EffRow := 64#16
@[expose] public def chat : EffRow := 128#16
@[expose] public def dialog : EffRow := 256#16
@[expose] public def sound : EffRow := 512#16
@[expose] public def hud : EffRow := 1024#16
@[expose] public def memoryRead : EffRow := 8192#16
@[expose] public def memoryWrite : EffRow := 16384#16

end Eff

private def labels {w : Nat} (value : BitVec w) (table : List (BitVec w × String)) : Std.Format :=
  let names := table.filterMap fun (mask, label) => if value &&& mask != 0 then some label else none
  let rest := value &&& ~~~(table.foldl (fun mask p => mask ||| p.1) 0)
  let extra := (List.range w).filterMap fun i => if rest.getLsbD i then some ("bit" ++ Std.format i) else none
  Std.Format.group ("{" ++ Std.Format.joinSep (names.map Std.Format.text ++ extra) ("," ++ Std.Format.line) ++ "}")

/-- Named execution requirements in bit order. -/
public def Req.format (v : ReqRow) : Std.Format := private_decl% labels v
  [(executor, "executor"), (position, "position"), (rotation, "rotation"), (dimension, "dimension"), (anchor, "anchor")]

/-- Named effects in bit order. -/
public def Eff.format (v : EffRow) : Std.Format := private_decl% labels v
  [(world, "world"), (scoreboardRead, "scoreboardRead"), (scoreboardWrite, "scoreboardWrite"),
   (persistentRead, "persistentRead"), (persistentWrite, "persistentWrite"), (persistentAlloc, "persistentAlloc"),
   (random, "random"), (chat, "chat"), (dialog, "dialog"), (sound, "sound"), (hud, "hud"),
   (failure, "failure"), (suspend, "suspend"), (memoryRead, "memoryRead"), (memoryWrite, "memoryWrite")]

/-- Render the coeffects and effects shared by diagnostics and IR documents. -/
public def Grade.format (g : Grade) : Std.Format :=
  if g == .pure then "pure" else Std.Format.group ("requires " ++ Req.format g.req ++ Std.Format.line ++ "effects " ++ Eff.format g.eff)

end Oria
