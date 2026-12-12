module

public import Oria.IR.Common.Type
public import Oria.Effect.Grade
public import Oria.IR.Common.TypeFormat
import Lean.PrivateName

namespace Oria

public inductive RepresentationLocation where
  | parameter (index : Nat)
  | result
  | body
  deriving BEq, DecidableEq, Repr

/-- Why a nominal Tree local cannot denote one exact lexical binding. -/
public inductive LocalScopeFailure where
  | unbound
  | ambiguous
  deriving BEq, DecidableEq, Repr

/-- One source-level dependency or physical function on a task diagnostic path. -/
public inductive TaskFrame where
  | physical (target : String) (source : Option Lean.Name)
  | source (name : Lean.Name)
  deriving BEq, DecidableEq, Repr

/-- Native quota bound and the target that attained it. -/
public structure TaskCharge where
  frame : TaskFrame
  cost : Nat
  deriving BEq, DecidableEq, Repr

/-- The command quota required by one scheduled callback. -/
public structure TaskBudget where
  configured : Nat
  resume : TaskCharge
  work : TaskCharge
  park : TaskCharge
  capacity : Nat := 1
  driver : Nat := 0
  deriving BEq, DecidableEq, Repr

/-- Smallest admissible server and pack budget. -/
@[expose] public def TaskBudget.sliceMinimum (b : TaskBudget) : Nat :=
  b.resume.cost + b.work.cost + b.park.cost

/-- Smallest admissible budget for a full callback. -/
@[expose] public def TaskBudget.minimum (b : TaskBudget) : Nat :=
  b.driver + b.capacity * b.sliceMinimum

/-- Conditions under which a region has no finite native command bound. -/
public inductive TaskCostFailure where
  | cycle
  | command (name : Lean.Name)
  | fragment
  | execute
  | depth
  deriving BEq, DecidableEq, Repr

public inductive Diagnostic where
  | duplicateObjectType (id : TypeId)
  | invalidObjectSchema (id : TypeId)
  | unresolvedObjectType (owner missing : TypeId)
  | unknownObjectType (id : TypeId)
  | persistentLayoutTooWide (type : ObjTy) (slots : Nat)
  | mutableNbtPersistence
  | invalidValueType (id : TypeId)
  | recursiveValueType (id : TypeId)
  | pointerValueField (owner : TypeId) (field : ObjTy)
  | unknownRoot (name : Lean.Name)
  | rootTypeMismatch (name : Lean.Name) (expected actual : ObjTy)
  | invalidRootInitializer (name : Lean.Name)
  | duplicatePersistentRoot (name : Lean.Name)
  | unknownNbtGlobal (owner : Lean.Name) (storage : String) (path : Nbt.Path) (schema : Nbt.Schema)
  | reservedScoreTable (name : String)
  | duplicateScoreTable (name : String)
  | unknownScoreTable (owner : Lean.Name) (name : String)
  | scoreTableMismatch (owner : Lean.Name) (name : String)
  | immutableScoreTarget (name : String)
  | reservedNbtGlobal (storage : String)
  | overlappingNbtGlobals (storage : String)
  | unknownConstructor (owner : TypeId) (name : Lean.Name)
  | constructorShapeMismatch
      (owner : TypeId)
      (name : Lean.Name)
      (expected actual : List ObjTy)
  | nonExhaustiveMatch (definition : Lean.Name)
  | redundantPattern (definition : Lean.Name) (row : Nat)
  | duplicateCommand (key : Lean.Name)
  | invalidCommandTemplate (key : Lean.Name)
  | unknownCommand (key : Lean.Name)
  | commandSignatureMismatch (key : Lean.Name)
  | commandTemplateMismatch (key : Lean.Name)
  | invalidCommandName (name : String)
  | invalidCommandToken (token : String)
  | invalidCommandText (text : String)
  | invalidCommandNbt (reason : String)
  | invalidResourceId (id : String)
  | duplicatePublicFunctionPath (path : String)
  | unresolvedTargetFunction (name : String)
  | artifactPathConflict (path : String)
  | reservedJsonCategory (category : String)
  | duplicateJsonResource (path : String)
  | numberProviderIntOutOfRange (path : String) (value : Int)
  | numberProviderNonFiniteFloat (path value : String)
  | unknownMcFunction (name : Lean.Name)
  | invalidMcFunctionEntry (name : Lean.Name)
  | duplicateFunction (name : Lean.Name)
  | unloweredRecursion
  | unsupportedRepresentation
      (definition : Lean.Name)
      (type : ObjTy)
      (location : RepresentationLocation)
  | unknownFunction (name : Lean.Name)
  | functionSignatureMismatch
      (name : Lean.Name)
      (expected actual : Signature)
  | invalidLocalScope
      (definition : Lean.Name)
      (type : ObjTy)
      (failure : LocalScopeFailure)
  | unsupportedMachineLowering (definition : Lean.Name)
  | invalidRegisterBudget (budget : Nat)
  | invalidRegisterAllocation (definition : Lean.Name)
  | invalidParallelTransfer
  | invalidTask (reason : String)
  | unboundedTaskRegion (reason : TaskCostFailure) (path : List TaskFrame)
  | taskBudgetTooSmall (budget : TaskBudget)
  deriving BEq, DecidableEq, Repr

open Std Std.Format

private def nameOf (n : Lean.Name) : Format := ((Lean.privateToUserName? n).getD n).toString
private def types (ts : List ObjTy) : Format := group ("(" ++ joinSep (ts.map ObjTy.format) ("," ++ line) ++ ")")
private def frame : TaskFrame → Format
  | .physical t (some n) => nameOf n ++ " (" ++ t ++ ")"
  | .physical t none => t
  | .source n => nameOf n
private def location : RepresentationLocation → Format
  | .parameter i => "parameter " ++ format (i+1)
  | .result => "result"
  | .body => "function body"
private def cause : TaskCostFailure → Format
  | .command n => "no native cost bound for command " ++ nameOf n
  | .fragment => "no native cost bound for command fragment"
  | .execute => "execute context traversal can fork"
  | .cycle => "cycle without a checkpoint"
  | .depth => "command graph traversal depth exhausted"

/-- Render a compiler diagnostic, retaining line breaks for nested signatures and call paths. -/
public def Diagnostic.format : Diagnostic → Format
  | .duplicateObjectType t => "Duplicate object type: " ++ t.format
  | .invalidObjectSchema t => "Invalid constructor schema for " ++ t.format
  | .unresolvedObjectType owner t => owner.format ++ " references an undefined object type: " ++ t.format
  | .unknownObjectType t => "Object type is not registered: " ++ t.format
  | .persistentLayoutTooWide t n => "Persistent layout exceeds 30 slots: " ++ t.format ++ " requires " ++ Std.format n
  | .mutableNbtPersistence => "Mutable NBT references are invocation-local; persist an immutable snapshot."
  | .invalidValueType t => "Invalid inline value layout for " ++ t.format
  | .recursiveValueType t => "Recursive inline layout for " ++ t.format ++ "; use a boxed recursive datatype."
  | .pointerValueField owner t => "Inline layout " ++ owner.format ++ " contains a pointer field: " ++ t.format
  | .unknownRoot n => "Persistent root is not registered: " ++ nameOf n
  | .rootTypeMismatch n e a => "Root " ++ nameOf n ++ " expects " ++ e.format ++ ", found " ++ a.format
  | .invalidRootInitializer n => "Invalid initializer for persistent root " ++ nameOf n
  | .duplicatePersistentRoot n => "Duplicate persistent root: " ++ nameOf n
  | .unknownNbtGlobal owner s p ty => "Unregistered NBT global in " ++ nameOf owner ++ ": " ++ s ++ " " ++ p.format ++
      nest 2 (line ++ "expected " ++ ty.format ++ "; register this document with Datapack.global.")
  | .reservedScoreTable n => "Reserved score table name: " ++ n
  | .duplicateScoreTable n => "Duplicate score table: " ++ n
  | .unknownScoreTable f n => "Unregistered score table in " ++ nameOf f ++ ": " ++ n ++ "; register it with Datapack.score."
  | .scoreTableMismatch f n => "Score table declaration mismatch in " ++ nameOf f ++ ": " ++ n
  | .immutableScoreTarget n => "Compiler constant used as a writable score: " ++ n
  | .reservedNbtGlobal s => "NBT storage name is reserved by the runtime: " ++ s
  | .overlappingNbtGlobals s => "Registered NBT paths overlap in storage " ++ s
  | .unknownConstructor t n => "Unknown constructor " ++ nameOf n ++ " for " ++ t.format
  | .constructorShapeMismatch t n e a => "Constructor " ++ nameOf n ++ " of " ++ t.format ++ " expects " ++ types e ++ ", found " ++ types a
  | .nonExhaustiveMatch n => "Non-exhaustive match in " ++ nameOf n
  | .redundantPattern n row => "Redundant pattern row " ++ Std.format row ++ " in " ++ nameOf n
  | .duplicateCommand n => "Duplicate command declaration: " ++ nameOf n
  | .invalidCommandTemplate n => "Invalid argument template for command " ++ nameOf n
  | .unknownCommand n => "Command is not registered: " ++ nameOf n
  | .commandSignatureMismatch n => "Command signature disagrees with the catalog: " ++ nameOf n
  | .commandTemplateMismatch n => "Command template or cost disagrees with the catalog: " ++ nameOf n
  | .invalidCommandName s => "Invalid Minecraft command name: " ++ s
  | .invalidCommandToken s => "Invalid command token: " ++ s
  | .invalidCommandText s => "Invalid command text: " ++ s
  | .invalidCommandNbt s => "Invalid command NBT: " ++ s
  | .invalidResourceId s => "Invalid resource identifier: " ++ s
  | .duplicatePublicFunctionPath p => "Duplicate exported function path: " ++ p
  | .unresolvedTargetFunction n => "Generated call has no target definition: " ++ n
  | .reservedJsonCategory c => "JSON resource category belongs to the function compiler: " ++ c
  | .duplicateJsonResource p => "Duplicate JSON resource: " ++ p
  | .numberProviderIntOutOfRange p value =>
      "Number provider " ++ p ++ " contains integer " ++ Std.format value ++ " outside the Int32 range."
  | .numberProviderNonFiniteFloat p value =>
      "Number provider " ++ p ++ " contains non-finite float " ++ value ++ "."
  | .artifactPathConflict p => "Conflicting datapack output path: " ++ p
  | .unknownMcFunction n => "Function is not registered with @[mcfunction]: " ++ nameOf n
  | .invalidMcFunctionEntry n => "Invalid datapack entry signature for " ++ nameOf n ++ "; use a nullary Unit entry."
  | .duplicateFunction n => "Duplicate function definition: " ++ nameOf n
  | .unloweredRecursion => "A local recursive call escaped scope lowering."
  | .unsupportedRepresentation n t where_ => "No representation for " ++ t.format ++ " in " ++ location where_ ++ " of " ++ nameOf n
  | .unknownFunction n => "Linked definition is missing: " ++ nameOf n
  | .functionSignatureMismatch n e a => "Function signature mismatch for " ++ nameOf n ++ ":" ++
      nest 2 (line ++ "expected " ++ e.format ++ line ++ "found    " ++ a.format)
  | .invalidLocalScope n t why => (if why == .unbound then ("Unbound" : Format) else "Ambiguous") ++ " local of type " ++ t.format ++ " in " ++ nameOf n
  | .unsupportedMachineLowering n => "Cannot lower function to Machine IR: " ++ nameOf n
  | .invalidRegisterBudget n => "Register budget " ++ Std.format n ++ " is below the six runtime registers."
  | .invalidRegisterAllocation n => "Invalid register allocation for " ++ nameOf n ++ "; inspect this function's Machine IR."
  | .invalidParallelTransfer => "Parallel transfer has overlapping destinations or an invalid temporary."
  | .invalidTask s => "Invalid task: " ++ s
  | .unboundedTaskRegion reason path => "Unbounded task region: " ++ cause reason ++
      nest 2 (line ++ "Call path: " ++ group (joinSep (path.map frame) (line ++ "→ ")))
  | .taskBudgetTooSmall b =>
      let item (label : String) (v : TaskCharge) := label ++ Std.format v.cost ++ " — " ++ frame v.frame
      let kind : Format := if b.capacity == 1 then "Task slice budget " else "Task callback budget "
      let driver : Format := if b.capacity == 1 then .nil else
        line ++ "Slots: " ++ Std.format b.capacity ++ ", scheduler: " ++ Std.format b.driver
      kind ++ Std.format b.configured ++ " is too small; minimum " ++ Std.format b.minimum ++ "." ++
        nest 2 (driver ++ line ++ item "Resume: " b.resume ++ line ++ item "Largest work region: " b.work ++
          line ++ item "Largest park routine: " b.park)

public instance : Std.ToFormat Diagnostic := ⟨Diagnostic.format⟩

end Oria
