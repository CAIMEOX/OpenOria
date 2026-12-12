module

public import Oria.Datapack.Artifact
public import Oria.Datapack.Report
public import Lean.Environment
import Oria.Meta.Collect
import Oria.Compiler
import Oria.NumberProvider.Encode.DP121
import Oria.Std.Manifest
import Oria.Runtime.GC
meta import all Oria.Meta.Datapack.Eval
import Qq.MetaM

namespace Oria.Datapack

-- Keep the structural analysis in the report thunk. Directory and ZIP exports
-- only need the encodings produced by artifact assembly.
private def providerProfile (spec : Spec) : Report.Providers := Id.run do
  let mut entries : Array Report.Provider := #[]
  let mut opaqueCount := 0
  for resource in spec.resources do
    match resource.content with
    | .json category _ =>
        let directory := category.segments.head?
        if directory == some (providerDirectory .int).render ||
            directory == some (providerDirectory .float).render then
          opaqueCount := opaqueCount + 1
    | .number value =>
        entries := entries.push {
          file := (resource.file spec.settings.ns).toString
          cost := value.cost
          repetition := value.repetitions[0]? }
  return { opaqueCount, entries := entries.qsort fun x y =>
    x.cost.nodes > y.cost.nodes || x.cost.nodes == y.cost.nodes && x.file < y.file }

private def compileCore (env : Lean.Environment) (spec : Spec) : Except Diagnostic (Artifact × Thunk Report) := do
  spec.check
  let settings := spec.settings
  let commands ← Oria.Command.Catalog.build
    (settings.commands.getD Std.Manifest.commandDeclarations)
  let objective ← match settings.objective with
    | some objective => pure objective
    | none => Oria.Command.Objective.parse (settings.ns.render ++ ".oria")
  let persistentRoots ← spec.persistentRoots.mapM fun (_, ref) => do
    let some root := PersistentRegistry.find? env ref.ref.name
      | throw (.unknownRoot ref.ref.name)
    unless root.initial.signature.result == ref.type do
      throw (.rootTypeMismatch ref.ref.name ref.type root.initial.signature.result)
    pure root
  let candidate ← Oria.collect env spec.roots commands persistentRoots
  let tables := Std.HashMap.ofList (spec.scores.toList.map fun t => (t.name, t))
  for member in candidate.members do
    for used in member.dependencies.scores do
      let some decl := tables[used.name]? | throw (.unknownScoreTable member.definition.source used.name.render)
      unless decl == used do throw (.scoreTableMismatch member.definition.source used.name.render)
    for root in member.dependencies.globals do
      unless spec.globals.any (fun declared => decide (declared.ref = root)) do
        throw (.unknownNbtGlobal member.definition.source root.storage.render root.path root.schema)
  let prepared ← Lower.Machine.prepare candidate
  let config : Lower.DP121.Config := {
    resourceNamespace := settings.ns
    directory := spec.internalDirectory
    objective
    registerBudget := settings.registerBudget
    sliceBudget := settings.sliceBudget
    taskSlots := settings.taskSlots
    globals := spec.globals
    scores := spec.scores
    rootNames := Std.HashMap.ofList (spec.persistentRoots.toList.map fun (id, ref) => (ref.ref.name, id))
    collectors := spec.collectors.map fun path => ⟨Runtime.GC.grade.handled, path, Runtime.GC.reference⟩ }
  let candidate ← if spec.collectors.isEmpty then pure candidate else do
    let roots := spec.persistentRoots.flatMap fun (id, ref) =>
      (prepared.table.kinds ref.type).toArray.zipIdx.filterMap fun (word, offset) =>
        match word with
        | .pointer _ => some (id, offset)
        | .scalar => none
    let gc := Runtime.GC.generate (← config.memory) prepared.persistent.scanners roots
    Oria.includeRuntime env candidate #[gc]
  let collected ← candidate.checkClosure
  let compiled ← Oria.Program.compile collected
  let source := compiled.closed
  let machine ← Lower.Machine.lowerProgram source prepared
  let (target, profile) ← Lower.DP121.lowerProfiled config machine candidate.commands spec.registrations
  let ⟨closed⟩ ← target.checkCalls
  let artifact ← Artifact.ofProgram spec target closed
  return (artifact, Thunk.mk fun _ => {profile.get with
    jsonFiles := (artifact.files.filter (·.path.extension == some "json")).size
    declaredResources := spec.resources.size
    providers := providerProfile spec
    bytes := artifact.files.foldl (fun n f => n + f.contents.utf8ByteSize) 0})

/-- Compile a specification and obtain its final file inventory statistics, physical
allocation costs, and worst-case task region quotas. -/
public def compileWithReport (env : Lean.Environment) (spec : Spec) : Except Diagnostic (Artifact × Report) := do
  let (artifact, report) ← compileCore env spec
  return (artifact, report.get)

/-- Compile an environment-backed specification to finite installable files. -/
public def compile (env : Lean.Environment) (spec : Spec) : Except Diagnostic Artifact :=
  Prod.fst <$> compileCore env spec

namespace Elab

open Lean Lean.Meta Lean.Elab.Command Qq

private def addDatapack (decl : Name) : CoreM Unit := do
  let attr ← getRef
  let env ← getEnv
  let artifactName := decl ++ `artifact
  if env.contains artifactName then
    throwErrorAt attr "generated datapack declaration `{artifactName}` already exists"
  let info ← getConstInfo decl
  unless info.levelParams.isEmpty do
    throwErrorAt attr "datapack declarations must have the closed type `Datapack.Spec`"
  let (_, staged) ← withoutModifyingEnv' do
    let spec ← MetaM.run' <| Eval.spec (mkConst decl)
    let artifact ← match compile env spec with
      | .ok artifact => pure artifact
      | .error diagnostic => throwErrorAt attr "datapack `{privateToUserName decl}`: {diagnostic}"
    addAndCompile (.defnDecl {
      name := artifactName
      levelParams := []
      type := q(Artifact)
      value := toExpr artifact
      hints := .opaque
      safety := .safe
    }) (logCompileErrors := true)
  setEnv staged

/-- Register a closed pack specification for the native Lake exporter. Validation and
emission of the pack take place when a datapack facet is built. -/
initialize specAttribute : TagAttribute ←
  registerTagAttribute `datapack_spec
    "Export a closed data-pack specification when a Lake datapack facet is requested."
    (validate := fun decl => do
      let info ← getConstInfo decl
      unless info.levelParams.isEmpty && (← MetaM.run' (isDefEq info.type q(Spec))) do
        throwError "datapack specifications must have the closed type `Datapack.Spec`")
    (applicationTime := .afterCompilation)

initialize datapackAttribute : TagAttribute ←
  registerTagAttribute `datapack
    "Compile a data-pack specification and publish its finite `.artifact`."
    (validate := fun decl => addDatapack decl)
    (applicationTime := .afterCompilation)

end Elab

end Oria.Datapack
