module

public import Lean.EnvExtension

namespace Oria

/-- A public Oria entry can depend on private functions, roots, and types in any
imported module. Persist their compiler metadata at every olean visibility level. -/
public def exportCompilerEntries {α : Type} (env : Lean.Environment) (entries : Lean.NameMap α) :
    Lean.OLeanEntries (Array (Lean.Name × α)) :=
  .uniform (entries.toArray.filter fun (name, _) => env.contains (skipRealize := false) name)

end Oria
