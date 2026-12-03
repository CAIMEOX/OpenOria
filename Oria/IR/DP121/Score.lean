module

public import Oria.Command.Syntax
public import Oria.IR.Common.Score
import Std.Data.String.ToInt
import Std.Data.String.ToNat

set_option doc.verso true
set_option linter.missingDocs true

namespace Oria.Target.DP121

/-- VM registers and named runtime state use the ordinary domain. -/
@[expose] public def OrdinaryName (t : Oria.Command.SyntaxToken) : Prop :=
  ¬ ['#','c','.'].IsPrefix t.text.toList ∧ ¬ ['#','g','.'].IsPrefix t.text.toList

public instance (t : Oria.Command.SyntaxToken) : Decidable (OrdinaryName t) := by unfold OrdinaryName; infer_instance

/-- A physical score holder. Literal and managed addresses retain their origin up to rendering. -/
public inductive ScoreHolder where
  | ordinary (token : Oria.Command.SyntaxToken) (valid : OrdinaryName token)
  | pooled (word : Int32)
  | managed (ns : Datapack.ResourceNamespace) (key : IR.Score.Key)
  deriving DecidableEq, Repr

public instance : BEq ScoreHolder := ⟨fun a b => decide (a = b)⟩

namespace ScoreHolder

/-- Select an ordinary token outside the compiler's value and table prefixes. -/
@[expose] public def ofToken (token : Oria.Command.SyntaxToken) (h : OrdinaryName token := by decide) : ScoreHolder :=
  .ordinary token h

/-- Validate an ordinary holder assembled during compilation. -/
public def checked (token : Oria.Command.SyntaxToken) : Except Diagnostic ScoreHolder :=
  if h : OrdinaryName token then .ok (.ordinary token h) else .error (.invalidCommandToken token.text)

/-- Native holder spelling. A signed decimal literal remains unambiguous at both Int32 extrema. -/
@[expose] public def text : ScoreHolder → String
  | .ordinary token _ => token.text
  | .pooled word => "#c." ++ word.toInt.repr
  | .managed ns key => "#g." ++ (ns.render ++ ":" ++ key.name.render ++ ":" ++ key.index.repr)

/-- The separation receipts are about native spellings, including arbitrary ordinary runtime tokens. -/
public theorem pooled_ne_ordinary (v : Int32) (t : Oria.Command.SyntaxToken) (h : OrdinaryName t) :
    (pooled v).text ≠ (ordinary t h).text := by
  intro eq
  apply h.1
  rw [← show (pooled v).text = t.text from eq]
  exact ⟨v.toInt.repr.toList, by simp [text]⟩

/-- Managed score tables and ordinary VM words occupy separate native holders. -/
public theorem managed_ne_ordinary (ns : Datapack.ResourceNamespace) (key : IR.Score.Key)
    (t : Oria.Command.SyntaxToken) (h : OrdinaryName t) :
    (managed ns key).text ≠ (ordinary t h).text := by
  intro eq
  apply h.2
  rw [← show (managed ns key).text = t.text from eq]
  exact ⟨(ns.render ++ ":" ++ key.name.render ++ ":" ++ key.index.repr).toList, by simp [text]⟩

/-- The pool and user-declared tables have different native prefixes. -/
public theorem pooled_ne_managed (v : Int32) (ns : Datapack.ResourceNamespace) (key : IR.Score.Key) :
    (pooled v).text ≠ (managed ns key).text := by
  intro eq
  have eq := congrArg (fun s : String => s.toList.take 3) eq
  simp [text, String.toList_append] at eq

/-- Distinct pool words have distinct holder names. -/
public theorem pooled_injective {x y : Int32} (h : (pooled x).text = (pooled y).text) : x = y := by
  apply Int32.toInt_inj.mp
  apply Int.repr_injective
  simpa [text] using h

private def address (ns : Datapack.ResourceNamespace) (k : IR.Score.Key) : String :=
  ns.render ++ ":" ++ k.name.render ++ ":" ++ k.index.repr

private theorem address_parts (ns : Datapack.ResourceNamespace) (k : IR.Score.Key) :
    (address ns k).toList.splitOn ':' = [ns.render.toList, k.name.render.toList, k.index.repr.toList] := by
  have hn : ':' ∉ ns.render.toList := fun h => by
    have bad := ns.property.2 ':' h
    simp [ResourceId.NamespaceCharacter] at bad
  have hp : ':' ∉ k.name.render.toList := fun h => by
    have bad := k.name.property.2.2 ':' h
    simp [ResourceId.PathCharacter, ResourceId.NamespaceCharacter] at bad
  have hi : ':' ∉ k.index.repr.toList := fun h => by
    rw [Nat.toList_repr] at h
    have bad := Nat.isDigit_of_mem_toDigits (by decide : 0 < 10) (by decide) h
    contradiction
  simpa [address, List.append_assoc] using List.splitOn_intercalate
    (ls := [ns.render.toList, k.name.render.toList, k.index.repr.toList]) ':' (by simp [hn,hp,hi, -Nat.toList_repr]) (by simp)

/-- A physical managed name uniquely determines its pack, table and static index. -/
public theorem managed_injective {ns ms : Datapack.ResourceNamespace} {a b : IR.Score.Key}
    (h : (managed ns a).text = (managed ms b).text) : ns = ms ∧ a = b := by
  have eq : address ns a = address ms b := by simpa only [text, String.append_right_inj, address] using h
  have parts := congrArg (fun s : String => s.toList.splitOn ':') eq
  rw [address_parts, address_parts] at parts
  simp only [List.cons.injEq, and_true] at parts
  exact ⟨Subtype.ext (String.toList_injective parts.1), by
    cases a; cases b
    congr 1
    · exact Subtype.ext (String.toList_injective parts.2.1)
    · exact Nat.repr_injective (String.toList_injective parts.2.2)⟩

/-- Identify the ordinary register domain without parsing rendered commands. -/
@[expose] public def isOrdinary : ScoreHolder → Bool
  | .ordinary .. => true
  | _ => false

end ScoreHolder

end Oria.Target.DP121
