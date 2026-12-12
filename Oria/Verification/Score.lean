module

public import Oria.Verification.Storage

set_option doc.verso true
set_option linter.missingDocs true

namespace Oria.Verification

open Std.Do

/-- Physical identity of a statically indexed table cell within this pack. -/
@[expose] public def ScoreKey.ofTable {m : Score.Access} {n : Nat} (t : Score.Table m n) (i : Fin n) : ScoreKey :=
  (t.slot i).key

/-- The table's registered name is the name component of each physical key. -/
@[simp] public theorem ScoreKey.name_ofTable {m : Score.Access} {n : Nat}
    (t : Score.Table m n) (i : Fin n) : (ofTable t i).name = t.name := rfl

/-- The bounded source index is the offset component of its physical key. -/
@[simp] public theorem ScoreKey.index_ofTable {m : Score.Access} {n : Nat}
    (t : Score.Table m n) (i : Fin n) : (ofTable t i).index = i.val := rfl

/-- The word observed by a source read: mutable cells use the initialized store and
constant cells use the value in their registered declaration. -/
@[expose] public def Store.score {W : Type} {m : Score.Access} {n : Nat}
    (s : Store W) (t : Score.Table m n) (i : Fin n) : Int32 :=
  match m with
  | .mutable => s.scores (.ofTable t i)
  | .constant => t.initial.get i

/-- Static table write. Only the mutable instance of the source table has a write operation. -/
@[expose] public def Store.setScore {W : Type} {n : Nat} (s : Store W)
    (t : Score.Table .mutable n) (i : Fin n) (v : Int32) : Store W :=
  s.putScore (.ofTable t i) v

/-- A host array view of a fixed-length table. Capturing this view in a proof does
not create a runtime buffer. -/
@[expose] public def Store.words {W : Type} {m : Score.Access} {n : Nat}
    (s : Store W) (t : Score.Table m n) : Array Int32 :=
  Array.ofFn fun i => s.score t i

/-- Fresh-load state for a declared mutable table. Existing matching-schema cells
retain their current values on reload; constant observations follow the declaration. -/
@[expose] public def Store.initializeTable {W : Type} {n : Nat}
    (s : Store W) (t : Score.Table .mutable n) : Store W :=
  {s with scores := fun k => if k.name = t.name then
      if h : k.index < n then t.initial.get ⟨k.index, h⟩ else s.scores k
    else s.scores k}

/-- The declaration supplies every word of a freshly initialized table. -/
@[simp] public theorem Store.score_initializeTable {W : Type} {n : Nat}
    (s : Store W) (t : Score.Table .mutable n) (i : Fin n) :
    (s.initializeTable t).score t i = t.initial.get i := by
  change (if t.name = t.name then if h : i.val < n then t.initial.get ⟨i.val, h⟩ else _ else _) = _
  rw [ite_eq_left rfl, dite_eq_left i.isLt]

/-- The logical array view always has its declared width. -/
@[simp] public theorem Store.size_words {W : Type} {m : Score.Access} {n : Nat}
    (s : Store W) (t : Score.Table m n) : (s.words t).size = n := by simp [Store.words]

/-- Indexing the host view and reading its bounded source cell agree. -/
@[simp] public theorem Store.getElem_words {W : Type} {m : Score.Access} {n : Nat}
    (s : Store W) (t : Score.Table m n) (i : Nat) (h : i < (s.words t).size) :
    (s.words t)[i] = s.score t ⟨i, by simpa only [Store.size_words] using h⟩ := by
  simp [Store.words]

/-- Updating a score preserves the entire native document store. -/
@[simp] public theorem Store.docs_setScore {W : Type} {n : Nat}
    (s : Store W) (t : Score.Table .mutable n) (i : Fin n) (v : Int32) :
    (s.setScore t i v).docs = s.docs := rfl

/-- Updating a score preserves the application world. -/
@[simp] public theorem Store.world_setScore {W : Type} {n : Nat}
    (s : Store W) (t : Score.Table .mutable n) (i : Fin n) (v : Int32) :
    (s.setScore t i v).world = s.world := rfl

/-- Every typed NBT global preserves its decoded value across a score write. -/
@[simp] public theorem Store.view_setScore {W A : Type} [Nbt.Repr A] {n : Nat}
    (s : Store W) (t : Score.Table .mutable n) (i : Fin n) (v : Int32) (g : Nbt.Global A) :
    (s.setScore t i v).view g = s.view g := rfl

/-- An overwritten cell observes the supplied word, including a same-value write. -/
@[simp] public theorem Store.score_setScore_self {W : Type} {n : Nat}
    (s : Store W) (t : Score.Table .mutable n) (i : Fin n) (v : Int32) :
    (s.setScore t i v).score t i = v := by simp [Store.setScore, Store.score, Store.putScore]

/-- Reassigning a cell its current word leaves the complete logical state unchanged. -/
@[simp] public theorem Store.setScore_current {W : Type} {n : Nat}
    (s : Store W) (t : Score.Table .mutable n) (i : Fin n) :
    s.setScore t i (s.score t i) = s := by
  cases s with
  | mk docs world scores =>
    apply congrArg (Store.mk docs world)
    funext k
    change (if k = ScoreKey.ofTable t i then scores (.ofTable t i) else scores k) = scores k
    split <;> simp_all

/-- Reads at different physical addresses retain their words across a score write. -/
public theorem Store.score_setScore_disjoint {W : Type} {m : Score.Access} {n k : Nat}
    (s : Store W) (write : Score.Table .mutable n) (i : Fin n) (v : Int32)
    (read : Score.Table m k) (j : Fin k)
    (different : ScoreKey.ofTable read j ≠ ScoreKey.ofTable write i) :
    (s.setScore write i v).score read j = s.score read j := by
  cases m <;> simp [Store.setScore, Store.score, Store.putScore, different]

/-- Distinct bounded indices of one table do not alias. -/
@[simp] public theorem Store.score_setScore_index {W : Type} {n : Nat}
    (s : Store W) (t : Score.Table .mutable n) (i : Fin n) (v : Int32) (j : Fin n) (different : j ≠ i) :
    (s.setScore t i v).score t j = s.score t j := by
  apply s.score_setScore_disjoint
  exact fun eq => different (Fin.ext (congrArg (fun k : ScoreKey => k.index) eq))

/-- Distinct registered table names have disjoint physical cells, independently of widths. -/
@[simp] public theorem Store.score_setScore_other {W : Type} {m : Score.Access} {n k : Nat}
    (s : Store W) (write : Score.Table .mutable n) (i : Fin n) (v : Int32)
    (read : Score.Table m k) (j : Fin k) (different : read.name ≠ write.name) :
    (s.setScore write i v).score read j = s.score read j := by
  apply s.score_setScore_disjoint
  exact fun eq => different (congrArg (fun k : ScoreKey => k.name) eq)

/-- A physical word write is exactly a host array update in the table view. -/
@[simp] public theorem Store.words_setScore_self {W : Type} {n : Nat}
    (s : Store W) (t : Score.Table .mutable n) (i : Fin n) (v : Int32) :
    (s.setScore t i v).words t = (s.words t).setIfInBounds i.val v := by
  apply Array.ext
  · simp
  · intro j left _
    have hj : j < n := by simpa only [Store.size_words] using left
    rw [Array.getElem_setIfInBounds (by simpa only [Store.size_words] using hj)]
    by_cases same : i.val = j
    · subst j
      simp
    · have different : (⟨j,hj⟩ : Fin n) ≠ i := fun eq => same (congrArg Fin.val eq).symm
      simp [same, different]

/-- Writing one table retains the complete array view of every differently named table. -/
@[simp] public theorem Store.words_setScore_other {W : Type} {m : Score.Access} {n k : Nat}
    (s : Store W) (write : Score.Table .mutable n) (i : Fin n) (v : Int32)
    (read : Score.Table m k) (different : read.name ≠ write.name) :
    (s.setScore write i v).words read = s.words read := by
  unfold Store.words
  exact congrArg Array.ofFn (funext fun j => s.score_setScore_other write i v read j different)

/-- An NBT write preserves the observed word at every score address. -/
public theorem Store.Frames.score_eq {W : Type} {s t : Store W} {k : StorageKey} {p : Selection}
    (h : s.Frames t k p) {m : Score.Access} {n : Nat} (g : Score.Table m n) (i : Fin n) :
    t.score g i = s.score g i := by cases m <;> simp [Store.score, h.scores]

/-- An NBT write preserves the entire array view of any score table. -/
public theorem Store.Frames.words_eq {W : Type} {s t : Store W} {k : StorageKey} {p : Selection}
    (h : s.Frames t k p) {m : Score.Access} {n : Nat} (g : Score.Table m n) : t.words g = s.words g := by
  unfold Store.words
  exact congrArg Array.ofFn (funext (h.score_eq g))

/-- Under the checkpoint rely policy an owned cell preserves its observed word. -/
public theorem Store.PreservesScores.score_eq {W : Type} {s t : Store W} {owned : ScoreKey → Prop}
    (h : s.PreservesScores owned t) {m : Score.Access} {n : Nat} {g : Score.Table m n} {i : Fin n}
    (protect : owned (.ofTable g i)) : t.score g i = s.score g i := by
  cases m with
  | constant => rfl
  | mutable => exact h _ protect

/-- Owning all cells of a table preserves any predicate on its complete word array. -/
public theorem Store.PreservesScores.words_eq {W : Type} {s t : Store W} {owned : ScoreKey → Prop}
    (h : s.PreservesScores owned t) {m : Score.Access} {n : Nat} {g : Score.Table m n}
    (protect : ∀ i, owned (.ofTable g i)) : t.words g = s.words g := by
  unfold Store.words
  exact congrArg Array.ofFn (funext fun i => h.score_eq (protect i))

/-- A constant table read returns its declared word in any source model. -/
public theorem readConstScore_wp {σ : Type} {m : Model σ} {ctx : Context σ} {s : σ} {n : Nat}
    {t : Score.Table .constant n} {i : Fin n} {Q : PostCond (Value .i32) (Shape σ)}
    (next : (Q.1 (.i32 (t.initial.get i)) s).down) : Satisfies (denote m ctx (t.read i)) Q s := by
  rw [denote_constantScore, satisfies_value]
  exact next

/-- Read the word of an initialized score cell and run the normal continuation in the same state. -/
public theorem readScore_wp {W : Type} {rely : Store W → Store W → Prop} {ctx : Context (Store W)} {s : Store W}
    {m : Score.Access} {n : Nat} {t : Score.Table m n} {i : Fin n} {Q : PostCond (Value .i32) (Shape (Store W))}
    (next : (Q.1 (.i32 (s.score t i)) s).down) : Satisfies (denote (Store.model rely) ctx (t.read i)) Q s := by
  cases m with
  | constant => exact readConstScore_wp next
  | mutable =>
    rw [denote_mutableScore, Store.satisfies_readScore]
    exact next

/-- Mutable score assignment always reaches its continuation with the updated state. -/
public theorem writeScore_wp {W : Type} {rely : Store W → Store W → Prop} {ctx : Context (Store W)} {s : Store W}
    {n : Nat} {t : Score.Table .mutable n} {i : Fin n} {x : Val Int32 r} {v : Int32}
    {Q : PostCond (Value .unit) (Shape (Store W))}
    (seen : observe ctx x = some (.i32 v)) (next : (Q.1 .unit (s.setScore t i v)).down) :
    Satisfies (denote (Store.model rely) ctx (t.write i x)) Q s := by
  rw [denote_writeScore seen, Store.satisfies_putScore]
  exact next

/-- A resumable checkpoint transports the view of protected score cells. The rely
relation may change all other cells, NBT documents and the game world. -/
public theorem checkpoint_score_wp {W : Type} {rely : Store W → Store W → Prop} {ctx : Context (Store W)}
    {s : Store W} {owned : ScoreKey → Prop} {t : Score.Table mode n} {i : Fin n}
    {Q : PostCond (Value .unit) (Shape (Store W))}
    (existsStep : ∃ u, rely s u) (respects : ∀ u, rely s u → s.PreservesScores owned u)
    (protect : owned (.ofTable t i))
    (next : ∀ u, rely s u → u.score t i = s.score t i → (Q.1 .unit u).down) :
    Satisfies (denote (Store.model rely) ctx Task.checkpoint) Q s := by
  apply checkpoint_wp
  · obtain ⟨u, step⟩ := existsStep
    exact ⟨u, (Store.model_resume rely false s u).mpr step⟩
  · intro u resume
    have step := (Store.model_resume rely false s u).mp resume
    exact next u step ((respects u step).score_eq protect)

end Oria.Verification
