module

public import Oria.Language.Builder
public import Lean.Elab.Command
public import Lean.EnvExtension
public import Oria.Meta.Objects
public import Oria.IR.Tree.Dependencies
public import Oria.Verification
import Lean.Meta.Tactic.Simp.Attr
import Oria.Meta.Registry
meta import all Oria.Meta.McFunction.Eval
meta import all Oria.Language.Builder
meta import all Oria.Verification
import Lean.Compiler.IR.EmitUtil
import Qq.MetaM

namespace Oria.McFunctionRegistry

open Lean

/-- Stable metadata persisted for one attributed object function. -/
public structure Entry where
  signature : Signature
  signatureName : Name
  refName : Name
  callName : Name
  elaborated : Option ElaboratedDef

private instance : Inhabited Entry where
  default :=
    { signature := { args := [], result := .unit, grade := .pure }
      signatureName := .anonymous
      refName := .anonymous
      callName := .anonymous
      elaborated := none }

private initialize declarations : MapDeclarationExtension Entry ←
  mkMapDeclarationExtension (exportEntriesFn := exportCompilerEntries)

public def find? (env : Environment) (decl : Name) : Option Entry :=
  declarations.find? env decl

private def insert (env : Environment) (decl : Name) (entry : Entry) : Environment :=
  declarations.insert env decl entry

public def elaborate
    (env : Environment) (decl : Name) :
    Except Diagnostic ElaboratedDef := do
  let some entry := find? env decl
    | throw (.unknownMcFunction decl)
  let some elaborated := entry.elaborated
    | throw (.invalidMcFunctionEntry decl)
  unless elaborated.source == decl && elaborated.signature == entry.signature do
    throw (.invalidMcFunctionEntry decl)
  pure elaborated

end Oria.McFunctionRegistry

namespace Oria.McFunction

open Lean Lean.Elab Lean.Elab.Command Lean.Meta
open Oria.IR
open Qq

private structure ValueParam where
  code : Q(ObjTy)
  value : Q(IR.Tree.Expr $code)

private structure Shape where
  signature : Q(Signature)
  callValue : Expr

private def valView (type : Expr) :
    MetaM ((A : Q(Type)) × (a : Q(ObjTy)) × Q(Object $A $a) × Q(Region)) := do
  let type ← withReducible <| whnf type
  let_expr Val source region code object := type
    | throwError "mcfunction parameters must have type `Val A`{indentExpr type}"
  pure ⟨source, code, object, region⟩

private def progView (type : Expr) :
    MetaM (Q(Grade) × (A : Q(Type)) × (a : Q(ObjTy)) × Q(Object $A $a) × Q(Region)) := do
  let type ← withReducible <| whnf type
  let_expr Prog grade source region code object := type
    | throwError "mcfunction result must have type `Prog grade A`{indentExpr type}"
  pure ⟨grade, source, code, object, region⟩

private def treeArgs (params : Array ValueParam) :
    (types : Q(List ObjTy)) × Q(Args IR.Tree.Expr $types) :=
  params.foldr (init := ⟨q([]), q(Args.nil)⟩) fun param ⟨types, args⟩ =>
    ⟨q($(param.code) :: $types), q(Args.cons $(param.value) $args)⟩

private def analyze (decl type : Expr) : MetaM Shape :=
  forallTelescopeReducing type fun values result => do
    let mut params := #[]
    for value in values do
      let localDecl ← value.fvarId!.getDecl
      if localDecl.binderInfo == .implicit && (← isDefEq localDecl.type q(Region)) then
        continue
      unless localDecl.binderInfo == .default do
        throwError "mcfunction parameters must be explicit"
      let ⟨source, code, object, region⟩ ← valView localDecl.type
      if source.hasFVar || code.hasFVar then
        throwError "mcfunction parameter types must be closed"
      have value : Q(@Val $source $region $code $object) := value
      params := params.push { code, value := q(Val.expr $value) }
    let ⟨grade, resultSource, resultCode, object, region⟩ ← progView result
    if grade.hasFVar || resultSource.hasFVar || resultCode.hasFVar then
      throwError "mcfunction result type and grade must not depend on parameters"
    let ⟨codes, args⟩ := treeArgs params
    let decl : Q(DeclRef ⟨$codes, $resultCode, $grade⟩) := decl
    let tree : Q(IR.Tree.Tree $grade $resultCode) := q(IR.Tree.Tree.perform (.call $decl $args))
    let call := q(@makeProg $grade $resultSource $region $resultCode $object (pure $tree))
    let callValue ← mkLambdaFVars values call
    pure { signature := q(⟨$codes, $resultCode, $grade⟩), callValue }

private def localIRClosure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut pending := roots
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if !seen.contains name then
      seen := seen.insert name
      if let some decl := Lean.IR.findEnvDecl env name then
        pending := (Lean.IR.collectUsedDecls env [decl]).toList ++ pending
  return seen

private def exposeIRForMeta (env : Environment) (root : Name) : Environment :=
  (localIRClosure env [root]).toList.foldl setDeclMeta env

private def addDefinition
    (name : Name) (type value : Expr)
    (hints : ReducibilityHints := .opaque) :
    CoreM Unit := do
  addAndCompile (.defnDecl {
    name
    levelParams := []
    type
    value
    hints
    safety := .safe
  }) (logCompileErrors := true)

private def generatedNames (decl : Name) : Name × Name × Name :=
  (decl ++ `signature, decl ++ `ref, decl ++ `call)

private def addCallEquation (callName : Name) (type : Expr) (ref : Expr) : CoreM Unit := do
  let (type, proof) ← MetaM.run' <| forallTelescopeReducing type fun params result => do
    let_expr DeclRef sig := ← inferType ref | throwError "invalid call reference"
    let ⟨_, source, _, object, r⟩ ← progView result
    withLocalDeclD `σ q(Type) fun σ => do
      have σ : Q(Type) := σ
      withLocalDeclD `model q(Verification.Model $σ) fun m =>
        withLocalDeclD `ctx q(Verification.Context $σ) fun ctx => do
          let family := q(fun a : ObjTy => Option (Verification.Value a))
          let mut obs := mkAppN (mkConst ``Args.nil [Level.zero, Level.zero]) #[mkConst ``ObjTy, family]
          let mut args := mkAppN (mkConst ``Args.nil [Level.zero, Level.zero]) #[mkConst ``ObjTy, mkConst ``IR.Tree.Expr]
          for param in params.reverse do
            let decl ← param.fvarId!.getDecl
            if decl.binderInfo == .implicit && (← isDefEq decl.type q(Region)) then continue
            let ⟨_, a, _, _⟩ ← valView decl.type
            obs ← mkAppOptM ``Args.cons #[mkConst ``ObjTy, family, a, none,
              ← mkAppM ``Verification.observe #[ctx, param], obs]
            args ← mkAppOptM ``Args.cons #[mkConst ``ObjTy, mkConst ``IR.Tree.Expr, a, none,
              ← mkAppM ``Val.expr #[param], args]
          let proof ← mkAppOptM ``Verification.denote_named_call #[σ, source, sig, r, object, m, ctx, ref, args]
          let eq ← inferType proof
          let_expr Eq ty lhs _ := eq | throwError "invalid call specification"
          let lhs := mkAppN lhs.getAppFn (lhs.getAppArgs.pop.push (mkAppN (mkConst callName) params))
          let rhs ← mkAppM ``Verification.Model.callAction #[m, ref, obs]
          let binders := (#[σ, m, ctx] : Array Expr) ++ params
          let type ← mkForallFVars binders (mkApp3 eq.getAppFn ty lhs rhs)
          let proof ← mkLambdaFVars binders proof
          pure (type, proof)
  let name := callName ++ `denote
  addDecl (.thmDecl {name, levelParams := [], type, value := proof})
  addDocStringCore name "The named call's logical result under the current model's callee contract."
  MetaM.run' <| addSimpTheorem simpExtension name true false .global 1000

private initialize forwards : TagDeclarationExtension ← mkTagDeclarationExtension

private def emitCall (decl : Name) (ty : Expr) (shape : Shape) : CoreM Unit := do
  let (signatureName, refName, callName) := generatedNames decl
  addDefinition signatureName q(Signature) shape.signature .abbrev
  let sig : Q(Signature) := mkConst signatureName
  addDefinition refName q(DeclRef $sig) q(⟨.named $decl⟩ : DeclRef $sig)
  let bodyName := mkPrivateName (← getEnv) (callName ++ `body)
  withoutExporting do
    addDefinition bodyName ty shape.callValue
  addDefinition callName ty (mkConst bodyName)
  modifyEnv (exposeIRForMeta · callName)
  addCallEquation callName ty (mkConst refName)

private def reserveSignature (decl : Name) (attr : Syntax) (kind : AttributeKind) : CoreM Unit := do
  Attribute.Builtin.ensureNoArgs attr
  unless kind == .global do throwErrorAt attr "a forward signature is global"
  let .str name "sourceSignature" := decl | throwErrorAt attr "expected a named function signature"
  let .defnInfo info ← getConstInfo decl | throwErrorAt attr "expected a closed source function type"
  unless info.levelParams.isEmpty do throwErrorAt attr "expected a monomorphic source signature"
  let (s, r, c) := generatedNames name
  for n in [name, s, r, c, c ++ `denote] do
    if (← getEnv).contains n then throwErrorAt attr "declaration `{n}` already exists"
  let shape ← MetaM.run' <| analyze (mkConst r) info.value
  emitCall name info.value shape
  modifyEnv fun env => forwards.tag env r

initialize registerBuiltinAttribute {
  name := `mcfunction_forward
  descr := "Reserve the typed call of a source signature."
  applicationTime := .afterCompilation
  add := reserveSignature
}

/-- Declare the full Lean signature of a later attributed definition. Its typed call
is available immediately; dependency linking requires the definition's actual recipe. -/
macro priv:("private ")? "mcfunction_signature " id:ident " : " ty:term : command => do
  let signature := mkIdentFrom id (id.getId ++ `sourceSignature)
  if priv.isSome then `(@[mcfunction_forward] private abbrev $signature : Type := $ty)
  else `(@[mcfunction_forward] public abbrev $signature : Type := $ty)

private def addMcFunction
    (decl : Name) (attr : Syntax) (kind : AttributeKind) : CoreM Unit := do
  Attribute.Builtin.ensureNoArgs attr
  unless kind == .global do
    throwErrorAt attr "`mcfunction` only supports a global attribute"
  let env ← getEnv
  if env.getModuleIdxFor? decl |>.isSome then
    throwErrorAt attr "`mcfunction` must be applied in the declaration's defining module"
  if McFunctionRegistry.find? env decl |>.isSome then
    throwErrorAt attr "declaration `{decl}` is already an mcfunction"
  let some asyncInfo := env.findAsync? decl
    | throwErrorAt attr "unknown declaration `{decl}`"
  let info := asyncInfo.toConstantVal
  unless info.levelParams.isEmpty do
    throwErrorAt attr "mcfunction declarations cannot be universe-polymorphic"
  if let .defnInfo definition := asyncInfo.toConstantInfo then
    if definition.value.hasSorry then return
    unless definition.safety == .safe do
      throwErrorAt attr "mcfunction declarations must be safe definitions"
  let (signatureName, refName, callName) := generatedNames decl
  let recipeName := decl ++ `recipe
  let reserved := forwards.isTagged env refName
  if reserved then
    unless (env.getModuleIdxFor? refName).isNone do throwErrorAt attr "complete the forward signature in its defining module"
    let sameType ← MetaM.run' <| isDefEq (← getConstInfo callName).type info.type
    unless sameType do throwErrorAt attr "definition of `{decl}` must have the declared Lean type{indentExpr (← getConstInfo callName).type}"
  let callNames := if reserved then [] else [signatureName, refName, callName, callName ++ `denote]
  for name in recipeName :: (decl ++ `defined) :: callNames do
    if env.contains name then
      throwErrorAt attr "generated mcfunction declaration `{name}` already exists"
  let shape ← MetaM.run' <| analyze (mkConst refName) info.type
  let (_, staged) ← withoutModifyingEnv' do
    modifyEnv (exposeIRForMeta · decl)
    let recipeValue ← MetaM.run' do
      let u ← getDecLevel info.type
      have F : Q(Type $u) := info.type
      have sig : Q(Signature) := shape.signature
      have build : Q($F) := mkConst decl
      let builder ← synthInstanceQ q(BuildFn $F $sig)
      pure q(@McFunction.Internal.capture $F $sig $decl $build $builder)
    let elaborated ← MetaM.run' do
      let recipe ←
        match ← McFunction.Eval.recipe recipeValue with
        | .ok recipe => pure recipe
        | .error error => throwErrorAt attr "failed to evaluate mcfunction `{decl}`: {error}"
      pure (McFunction.Internal.Recipe.compile recipe)
    match ObjectRegistry.checkPersistent (← getEnv)
        elaborated.definition.dependencies.persistentTypes.toArray with
    | .ok () => pure ()
    | .error diagnostic => throwErrorAt attr "{diagnostic}"
    unless reserved do emitCall decl info.type shape
    addDefinition recipeName q(McFunction.Internal.Recipe) recipeValue
    addDocStringCore recipeName "The sealed source definition shared by compilation and program verification."
    let (claim, witness) ← MetaM.run' do
      let claim ← mkAppM ``Verification.Defines #[mkConst recipeName, mkConst refName, mkConst decl]
      let witness ← mkAppM ``Verification.Defines.capture #[toExpr decl, mkConst decl]
      return (claim, witness)
    addDecl (.thmDecl {name := decl ++ `defined, levelParams := [], type := claim, value := witness})
    addDocStringCore (decl ++ `defined) "The compiler recipe associates this name and signature with its source builder."
    setEnv <| McFunctionRegistry.insert (← getEnv) decl {
      signature := elaborated.signature
      signatureName
      refName
      callName
      elaborated := some elaborated
    }
  setEnv staged

initialize registerBuiltinAttribute {
  name := `mcfunction
  descr := "Reify a closed `Val ... → Prog ...` builder as an Oria object function."
  applicationTime := .afterCompilation
  add := addMcFunction
}

end Oria.McFunction
