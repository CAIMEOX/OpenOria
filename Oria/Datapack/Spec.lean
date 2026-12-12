module

public import Oria.Datapack.Resource
public import Oria.Datapack.Version
public import Oria.NumberProvider.Core
public import Lean.Data.Json.FromToJson.Basic
public import Oria.IR.Common.Reference
public import Oria.Command.Argument
public import Oria.Language.Persistent
public import Oria.Language.NbtGlobal
import all Oria.Language.Persistent
import Std.Data.TreeSet.Basic
import Std.Data.HashSet.Basic

namespace Oria.Datapack

/-- The two automatically scheduled phases of one data pack. -/
public inductive Hook where
  | load
  | tick
  deriving BEq, DecidableEq, Repr

public inductive Registration where
  | entry {g : Grade} (path : PublicFunctionPath) (ref : IR.DeclRef ⟨[], .unit, g⟩)
  | hook {g : Grade} (phase : Hook) (ref : IR.DeclRef ⟨[], .unit, g⟩)
      (available : g.req ||| Req.server = Req.server)
  | task {g : Grade} (path : PublicFunctionPath) (ref : IR.DeclRef ⟨[], .unit, g⟩)
      (available : g.req ||| Req.server = Req.server)

namespace Registration

@[expose] public def reference : Registration → IR.DeclRef.Some
  | .entry _ ref | .hook _ ref _ | .task _ ref _ => ⟨_, ref⟩

@[expose] public def publicPath : Registration → Option PublicFunctionPath
  | .entry path _ | .task path _ _ => some path
  | .hook _ _ _ => none

public theorem arguments_empty (r : Registration) : r.reference.sig.args = [] := by
  cases r <;> rfl

public theorem result_unit (r : Registration) : r.reference.sig.result = .unit := by
  cases r <;> rfl

public theorem hook_requirements {g : Grade} (h : Hook)
    (ref : IR.DeclRef ⟨[], .unit, g⟩) (available : g.req ||| Req.server = Req.server) :
    (Registration.hook h ref available).reference.sig.grade.req ||| Req.server = Req.server := available

end Registration

public structure Settings where
  ns : ResourceNamespace
  description : String := ""
  version : Version := .dp121
  commands : Option (List Oria.Command.Decl) := none
  objective : Option Oria.Command.Objective := none
  registerBudget : Nat := 128
  sliceBudget : Nat := 20000
  /-- Maximum simultaneously live tasks. Aliases share a task definition's slot. -/
  taskSlots : Nat := 1

/-- A native JSON value or a closed expression whose domain selects its provider registry. -/
public inductive ResourceContent where
  | json (category : ResourcePath) (value : Lean.Json)
  | number {d : NumberProvider.Domain} (value : NumberProvider.Number d)

/-- A registered resource. An absent namespace resolves against the effective pack
settings, including when a specification is reused. -/
public structure JsonResource where
  ns : Option ResourceNamespace
  path : ResourcePath
  content : ResourceContent

/-- Directory of a context number provider in the target data pack. -/
@[expose] public def providerDirectory : NumberProvider.Domain → ResourcePath
  | .int => "context_int_provider"
  | .float => "context_float_provider"

/-- Validated registry directory for collision checks and artifact assembly. -/
@[expose] public def JsonResource.category (r : JsonResource) : ResourcePath :=
  match r.content with
  | .json category _ => category
  | .number (d := d) _ => providerDirectory d

/-- Relative installation path, shared by diagnostics and artifact assembly. -/
public def JsonResource.file (r : JsonResource) (defaultNs : ResourceNamespace) : System.FilePath :=
  (("data" : System.FilePath) / (r.ns.getD defaultNs).render / r.category.render / r.path.render).addExtension "json"

public structure Spec where
  settings : Settings
  registrations : Array Registration := #[]
  persistentRoots : Array (ResourceId × IR.RootRef.Some) := #[]
  globals : Array IR.Nbt.GlobalDecl := #[]
  collectors : Array PublicFunctionPath := #[]
  resources : Array JsonResource := #[]
  /-- Scalar tables owned by the effective pack namespace. -/
  scores : Array IR.Score.Decl := #[]

public abbrev Builder := StateM Spec

public def entry {g : Grade} (path : PublicFunctionPath) (ref : IR.DeclRef ⟨[], .unit, g⟩) :
    Builder Unit := modify fun spec =>
  { spec with registrations := spec.registrations.push (.entry path ref) }

/-- Launch one server-context task and resume it in bounded slices on subsequent game ticks. -/
public def task {g : Grade} (path : PublicFunctionPath) (ref : IR.DeclRef ⟨[], .unit, g⟩)
    (available : g.req ||| Req.server = Req.server := by native_decide) : Builder Unit :=
  modify fun spec => { spec with registrations := spec.registrations.push (.task path ref available) }

public def onLoad {g : Grade} (ref : IR.DeclRef ⟨[], .unit, g⟩)
    (available : g.req ||| Req.server = Req.server := by native_decide) : Builder Unit :=
  modify fun spec => { spec with registrations := spec.registrations.push (.hook .load ref available) }

public def onTick {g : Grade} (ref : IR.DeclRef ⟨[], .unit, g⟩)
    (available : g.req ||| Req.server = Req.server := by native_decide) : Builder Unit :=
  modify fun spec => { spec with registrations := spec.registrations.push (.hook .tick ref available) }

/-- Register a source root under one stable persistent storage identity. -/
public def root {A : Type} {a : ObjTy} [Object A a]
    (id : ResourceId) (value : Persistent.Root A) : Builder Unit :=
  private_decl% modify fun spec =>
    { spec with persistentRoots := spec.persistentRoots.push (id, ⟨a, value.ref⟩) }

/-- Register an owned native subtree and its first-load initializer. The storage name is
relative to this datapack's namespace; runtime and persistent storage names are reserved. -/
public def global {a : Type} [Nbt.Repr a] (value : Nbt.Global a) : Builder Unit :=
  private_decl% modify fun spec => { spec with globals := spec.globals.push value.definition }

/-- Export a maintenance entry that runs after the ordinary invocation has returned. -/
public def collector (path : PublicFunctionPath) : Builder Unit :=
  modify fun spec => { spec with collectors := spec.collectors.push path }

/-- Register an owned scoreboard table, including all of its static cells. -/
public def score {m n} (t : Score.Table m n) : Builder Unit :=
  modify fun spec => {spec with scores := spec.scores.push t.decl}

private def resource (r : JsonResource) : Builder Unit :=
  modify fun spec => {spec with resources := spec.resources.push r}

/-- Register a native JSON resource using the value's host encoder. Category and path
may contain multiple validated segments. Supply {lit}`ns := some "minecraft"` to
select a namespace other than this pack's. -/
public def json {α : Type u} [Lean.ToJson α] (category path : ResourcePath) (value : α)
    (ns : Option ResourceNamespace := none) : Builder Unit :=
  resource ⟨ns, path, .json category (Lean.toJson value)⟩

/-- Register a closed integer or float provider at `path` in `ns` or the effective
pack namespace. Artifact assembly validates its constants and encodes the expression. -/
public def numberProvider {d : NumberProvider.Domain} (path : ResourcePath)
    (value : NumberProvider.Number d) (ns : Option ResourceNamespace := none) : Builder Unit :=
  resource ⟨ns, path, .number value⟩

public def build (settings : Settings) (body : Builder Unit) : Spec :=
  (body.run { settings }).2

namespace Spec

public def internalDirectory (spec : Spec) : String :=
  Datapack.internalDirectory (spec.registrations.filterMap Registration.publicPath ++ spec.collectors)

public def roots (spec : Spec) : Array IR.DeclRef.Some :=
  spec.registrations.map Registration.reference

/-- Diagnose export collisions while preserving the registration sequence. -/
public def check (spec : Spec) : Except Diagnostic Unit := do
  if spec.settings.registerBudget < 6 then
    throw (.invalidRegisterBudget spec.settings.registerBudget)
  if spec.settings.taskSlots == 0 then
    throw (.invalidTask "taskSlots must be positive")
  let mut tableNames : Std.TreeSet ResourcePath := {}
  for t in spec.scores do
    if t.reserved then throw (.reservedScoreTable t.name.render)
    if tableNames.contains t.name then throw (.duplicateScoreTable t.name.render)
    tableNames := tableNames.insert t.name
  let mut resources : Std.HashSet (ResourceNamespace × ResourcePath × ResourcePath) := {}
  for r in spec.resources do
    if r.category.segments.head? == some "function" then throw (.reservedJsonCategory r.category.render)
    let key := (r.ns.getD spec.settings.ns, r.category, r.path)
    if resources.contains key then throw (.duplicateJsonResource (r.file spec.settings.ns).toString)
    resources := resources.insert key
  let mut paths : Std.TreeSet PublicFunctionPath := {}
  for r in spec.registrations do
    if let some path := r.publicPath then
      if paths.contains path then throw (.duplicatePublicFunctionPath path.render)
      paths := paths.insert path
    if let .task path _ _ := r then
      let cancel ← (PublicFunctionPath.parse (path.render ++ "/cancel")).mapError
        (fun | .invalidResourceId value => .invalidResourceId value)
      if paths.contains cancel then throw (.duplicatePublicFunctionPath cancel.render)
      paths := paths.insert cancel
  for path in spec.collectors do
    if paths.contains path then throw (.duplicatePublicFunctionPath path.render)
    paths := paths.insert path
  let mut ids : Std.TreeSet String := {}
  let mut names : Std.HashSet Lean.Name := {}
  for (id, root) in spec.persistentRoots do
    unless id.text.startsWith (spec.settings.ns.render ++ ":") do
      throw (.invalidResourceId id.text)
    if ids.contains id.text || names.contains root.ref.name then
      throw (.duplicatePersistentRoot root.ref.name)
    ids := ids.insert id.text
    names := names.insert root.ref.name
  for (decl, i) in spec.globals.zipIdx do
    let root := decl.ref
    (Oria.Command.Literal.path root.path).check
    (Oria.Command.Literal.nbt decl.initial).check
    if root.storage.render == "runtime" || root.storage.render == "persistent" then
      throw (.reservedNbtGlobal root.storage.render)
    for decl in spec.globals.extract 0 i do
      let other := decl.ref
      let left := root.path.head :: root.path.tail
      let right := other.path.head :: other.path.tail
      if root.storage == other.storage && (left.isPrefixOf right || right.isPrefixOf left) then
        throw (.overlappingNbtGlobals root.storage.render)

end Spec

end Oria.Datapack
