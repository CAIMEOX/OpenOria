module

public import Init.Data.Vector.Count

namespace Oria.Runtime.Tasks

/-- Observable state of the current or last submission of a definition. -/
public inductive Status where
  | idle | active | completed | failed | budgetError | cancelled

@[expose] public def Status.code : Status → Int32
  | .idle => 0 | .active => 1 | .completed => 2 | .failed => 3 | .budgetError => 4 | .cancelled => 5

/-- How a scheduler transition changes the number of occupied slots. -/
public inductive OccupancyChange where
  | allocate | retain | release

@[expose] public def OccupancyChange.update : OccupancyChange → Nat → Nat
  | .allocate => (· + 1)
  | .retain => id
  | .release => (· - 1)

/-- Each parked job retains its own continuation and submission or parking tick. -/
public structure Job (Owner Payload : Type) where
  owner : Owner
  stamp : Int32
  payload : Payload

public structure Pool (Owner Payload : Type) (slots : Nat) where
  jobs : Vector (Option (Job Owner Payload)) slots
  running : Option (Fin slots)

namespace Pool

variable {Owner Payload : Type} {slots : Nat}

@[expose] public def empty : Pool Owner Payload slots :=
  ⟨Vector.replicate slots none, none⟩

@[expose] public def liveCount (p : Pool Owner Payload slots) : Nat :=
  p.jobs.countP Option.isSome

@[expose] public def UniqueOwners (p : Pool Owner Payload slots) : Prop :=
  ∀ (i j : Fin slots) {a b}, p.jobs[i] = some a → p.jobs[j] = some b → a.owner = b.owner → i = j

@[expose] public def Due (p : Pool Owner Payload slots) (i : Fin slots) (tick : Int32) : Prop :=
  ∃ job, p.jobs[i] = some job ∧ job.stamp ≠ tick

public theorem due_iff {p : Pool Owner Payload slots} {i tick job} (present : p.jobs[i] = some job) :
    p.Due i tick ↔ job.stamp ≠ tick := by
  simp [Due, present]

/-- The selected running index always identifies an occupied slot. -/
@[expose] public def RunningOccupied (p : Pool Owner Payload slots) : Prop :=
  ∀ i, p.running = some i → ∃ job, p.jobs[i] = some job

/-- Model the selected slot and its ownership checks at task runtime boundaries. -/
public inductive Step : Pool Owner Payload slots → Fin slots → OccupancyChange →
    Pool Owner Payload slots → Prop where
  | submit {p i job} (idle : p.running = none) (free : p.jobs[i] = none)
      (absent : ∀ (j : Fin slots) {other}, p.jobs[j] = some other → other.owner ≠ job.owner) :
      Step p i .allocate ⟨p.jobs.set i (some job), none⟩
  | resume {p i tick} (idle : p.running = none) (due : p.Due i tick) :
      Step p i .retain { p with running := some i }
  | park {p i job tick payload} (running : p.running = some i) (found : p.jobs[i] = some job) :
      Step p i .retain ⟨p.jobs.set i (some { job with stamp := tick, payload }), none⟩
  | retire {p i job} (selected : p.running = none ∨ p.running = some i)
      (found : p.jobs[i] = some job) :
      Step p i .release ⟨p.jobs.set i none, none⟩

@[simp] public theorem empty_liveCount :
    (empty : Pool Owner Payload slots).liveCount = 0 := by
  simp [empty, liveCount, Vector.countP_replicate]

public theorem liveCount_le (p : Pool Owner Payload slots) : p.liveCount ≤ slots :=
  Vector.countP_le_size

/-- The counter update used in the emitted transition agrees with slot occupancy. -/
public theorem Step.liveCount {p q : Pool Owner Payload slots} {i change}
    (step : Step p i change q) : q.liveCount = change.update p.liveCount := by
  cases step with
  | submit _ free =>
    change p.jobs[i.val]'i.isLt = none at free
    simp [Pool.liveCount, Vector.countP_set, free, OccupancyChange.update]
  | resume => rfl
  | park _ found =>
    change p.jobs[i.val]'i.isLt = _ at found
    have positive := Vector.boole_getElem_le_countP (p := Option.isSome) (xs := p.jobs) i.isLt
    rw [found] at positive
    change 1 ≤ p.jobs.countP Option.isSome at positive
    simpa [Pool.liveCount, Vector.countP_set, found, OccupancyChange.update] using Nat.sub_add_cancel positive
  | retire _ found =>
    change p.jobs[i.val]'i.isLt = _ at found
    simp [Pool.liveCount, Vector.countP_set, found, OccupancyChange.update]

public theorem Step.peer {p q : Pool Owner Payload slots} {i j change}
    (step : Step p i change q) (other : j ≠ i) : q.jobs[j] = p.jobs[j] := by
  have different : i.val ≠ j.val := fun eq => other (Fin.ext eq.symm)
  cases step <;> simp [Vector.getElem_set_ne, different]

public theorem Step.runningOccupied {p q : Pool Owner Payload slots} {i change}
    (step : Step p i change q) : q.RunningOccupied := by
  intro j selected
  cases step with
  | resume _ due =>
    have same : i = j := Option.some.inj selected
    subst j
    obtain ⟨job, found, _⟩ := due
    exact ⟨job, found⟩
  | submit | park | retire => simp at selected

public theorem empty_uniqueOwners : (empty : Pool Owner Payload slots).UniqueOwners := by
  intro i j a b found
  simp [empty] at found

public theorem Step.uniqueOwners {p q : Pool Owner Payload slots} {i change}
    (step : Step p i change q) (unique : p.UniqueOwners) : q.UniqueOwners := by
  intro j k a b left right same
  by_cases jHere : j = i
  · subst j
    by_cases kHere : k = i
    · exact kHere.symm
    have old := (step.peer kHere).symm.trans right
    cases step with
    | submit _ _ absent =>
      simp at left
      exact False.elim (absent k old (same.symm.trans (congrArg Job.owner left.symm)))
    | resume => exact unique i k left old same
    | park _ found =>
      simp at left
      exact unique i k found old ((congrArg Job.owner left).trans same)
    | retire => simp at left
  · have old := (step.peer jHere).symm.trans left
    by_cases kHere : k = i
    · subst k
      cases step with
      | submit _ _ absent =>
        simp at right
        exact False.elim (absent j old (same.trans (congrArg Job.owner right.symm)))
      | resume => exact unique j i old right same
      | park _ found =>
        simp at right
        exact unique j i old found (same.trans (congrArg Job.owner right).symm)
      | retire => simp at right
    · exact unique j k old ((step.peer kHere).symm.trans right) same

end Pool
end Oria.Runtime.Tasks
