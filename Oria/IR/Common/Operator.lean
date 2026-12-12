module

public import Oria.IR.Common.I32
public import Oria.IR.Common.Type

namespace Oria.IR

/-- Strict typed unary operators shared by structured expressions and continuation IR. -/
public inductive UnaryOp : ObjTy → ObjTy → Type where
  | neg : UnaryOp .i32 .i32
  | not : UnaryOp .bool .bool
  /-- Erase a snapshot's schema witness while retaining its native pointer and outer tag. -/
  | snapshotView {s : Nbt.Schema} : UnaryOp (.snapshot s) (.nbt (some s.tag))

/--
Strict typed binary operators shared by structured expressions and continuation IR. Both operands
are evaluated before the operator; short-circuiting operations therefore do not belong here.
-/
public inductive BinaryOp : ObjTy → ObjTy → ObjTy → Type where
  | add : BinaryOp .i32 .i32 .i32
  | sub : BinaryOp .i32 .i32 .i32
  | mul : BinaryOp .i32 .i32 .i32
  | min : BinaryOp .i32 .i32 .i32
  | max : BinaryOp .i32 .i32 .i32
  | le : BinaryOp .i32 .i32 .bool
  | lt : BinaryOp .i32 .i32 .bool
  | eq : BinaryOp .i32 .i32 .bool
  | beq : BinaryOp .bool .bool .bool

/-- Signed scoreboard operations that fail on a zero right operand. -/
public inductive DivOp where
  | quotient | remainder
  deriving DecidableEq, BEq, Repr

/-- The same checked arithmetic is used by source semantics and constant folding. -/
@[expose] public def DivOp.eval : DivOp → Int32 → Int32 → Option Int32
  | .quotient => Oria.I32.divide
  | .remainder => Oria.I32.modulo

end Oria.IR
