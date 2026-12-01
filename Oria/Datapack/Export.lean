module

public import Oria.Datapack.Zip
import all Oria.Meta.Datapack
import all Oria.Meta.Datapack.Eval
import Lean.Meta.Eval
import Lake.Util.IO

namespace Oria.Datapack

open Lean System

private def moduleArtifacts (moduleName : Name) : MetaM (Array (Name × Artifact)) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? moduleName
    | throwError "module `{moduleName}` is not imported"
  Elab.datapackAttribute.ext.getModuleEntries env idx |>.mapM fun decl => do
    let artifact ← Eval.artifact (mkConst (decl ++ `artifact))
    pure (privateToUserName decl, artifact)

/-- Export every checked datapack declared in a compiled module. Each pack uses its source
name as a subdirectory. The file inventory owns generated files across incremental builds;
other files in the destination are preserved. Lean's search path must already be initialized. -/
public def exportModule (moduleName : Name) (destination : FilePath)
    (zip : Option ZipCompression := none) : IO Unit := do
  unsafe Lean.enableInitializersExecution
  let env ← importModules #[{module := moduleName, importAll := true}] {}
    (loadExts := true) (leakEnv := true)
  let artifacts ← Prod.fst <$> Lean.Meta.MetaM.toIO (moduleArtifacts moduleName)
    {fileName := moduleName.toString, fileMap := default, maxHeartbeats := 0}
    {env} {} {}
  let inventory := destination / "manifest.json"
  let previous : Array FilePath ← if ← inventory.pathExists then do
    let result := Json.parse (← IO.FS.readFile inventory) >>= fromJson?
    IO.ofExcept result
  else pure #[]
  let mut paths := #[]
  for (name, artifact) in artifacts do
    let folder : FilePath := name.toString
    unless folder.fileName == some name.toString do
      throw (.userError s!"datapack declaration needs a single output name: {name}")
    if let some method := zip then
      let archive := folder.addExtension "zip"
      artifact.writeZip (destination / archive) method
      paths := paths.push archive
    else
      for file in artifact.files do
        let path := folder / file.path
        Lake.createParentDirs (destination / path)
        IO.FS.writeFile (destination / path) file.contents
        paths := paths.push path
  let current := Std.HashSet.ofList paths.toList
  for path in previous do
    unless current.contains path do
      unless path.isRelative && !path.components.contains ".." do
        throw (.userError s!"invalid managed output path: {path}")
      Lake.removeFileIfExists (destination / path)
  Lake.createParentDirs inventory
  IO.FS.writeFile inventory ((toJson paths).pretty 120 ++ "\n")

end Oria.Datapack
