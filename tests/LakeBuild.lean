import Lean

open System Lean

private def build (dir : FilePath) (args : Array String) (mode := "deflate") : IO Unit := do
  let result ← IO.Process.output {
    cmd := "lake", args, cwd := dir, env := #[("ORIA_ZIP_COMPRESSION", some mode)] }
  unless result.exitCode == 0 do
    throw (.userError (result.stdout ++ result.stderr))

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (.userError message)

private def contents (dir : FilePath) : IO (Array String) := do
  let paths : Array FilePath ← IO.ofExcept <|
    Json.parse (← IO.FS.readFile (dir / "manifest.json")) >>= fromJson?
  paths.mapM (fun path => IO.FS.readFile (dir / path))

private def checkZip (zip loose : FilePath) (method := "deflate") : IO Unit := do
  discard <| IO.Process.run {
    cmd := (← IO.getEnv "ORIA_PYTHON").getD "python3",
    args := #["-I", "tests/check_zip.py", zip.toString, loose.toString, method] }

private def readJson (path : FilePath) : IO Json := do
  IO.ofExcept <| Json.parse (← IO.FS.readFile path)

private def stat (j : Json) (key : String) : IO Nat := IO.ofExcept (j.getObjValAs? Nat key)

private def checkProfile (report : Json) (pack : FilePath) : IO Unit := do
  let paths ← (← pack.walkDir).filterM (fun p => return !(← p.isDir))
  let functions := paths.filter (·.extension == some "mcfunction")
  let lines ← functions.foldlM (init := 0) fun n p => do
    return n + ((← IO.FS.readFile p).splitOn "\n").countP (fun s => !s.isEmpty)
  let bytes ← paths.foldlM (init := 0) fun n p => do return n + (← IO.FS.readBinFile p).size
  check (functions.size == (← stat report "functionCount")) "profile counts every installed function"
  check (functions.size == (← stat report "publicFunctions") + (← stat report "internalPlain") +
    (← stat report "internalMacro")) "profile partitions installed functions"
  check (lines == (← stat report "commands") && bytes == (← stat report "bytes")) "profile matches installed bytes and commands"
  check ((paths.filter (·.extension == some "json")).size == (← stat report "jsonFiles")) "profile counts JSON resources"
  let rows ← IO.ofExcept (report.getObjValAs? (Array Json) "sources")
  let owned ← rows.foldlM (init := 0) fun n row => do return n + (← stat row "commands")
  check (owned + (← stat report "runtimeCommands") == lines) "source and runtime charges partition physical commands"
  let providers ← IO.ofExcept (report.getObjVal? "providers")
  let #[row] ← IO.ofExcept (providers.getObjValAs? (Array Json) "entries")
    | throw (.userError "expected one typed provider in the consumer profile")
  let file ← IO.ofExcept (row.getObjValAs? String "file")
  check (file == "data/consumer/context_float_provider/speed_squared.json" &&
    (← (pack / file).pathExists)) "the profiled provider is installed in the float registry"
  let total ← IO.ofExcept (providers.getObjVal? "total")
  check ((← stat total "nodes") == 9 && (← stat total "storageReads") == 6 &&
    (← stat total "mathCalls") == 2) "both uses of length contribute to the expanded tree"
  let repeated ← IO.ofExcept (row.getObjVal? "repetition")
  check ((← IO.ofExcept (repeated.getObjValAs? (List Nat) "firstPath")) == [0] &&
    (← stat repeated "savedReads") == 1 && (← stat repeated "savedOperations") == 1)
    "the first operand identifies the repeated length and its estimated savings"

private def checkRegions (reports output : FilePath) : IO Unit := do
  let t ← IO.ofExcept ((← readJson (reports / "Game.preview.report.json")).getObjVal? "task")
  let regions ← IO.ofExcept (t.getObjValAs? (Array Json) "regions")
  let maxCost (key : String) := regions.foldlM (init := 0) fun n row => do return max n (← stat row key)
  check ((← stat t "maxWorkCost") == (← maxCost "workCost") && (← stat t "maxParkCost") == (← maxCost "parkCost")) "region maxima match the costed regions"
  check ((← stat t "minimumRequired") == (← stat t "resumeCost") + (← maxCost "workCost") + (← maxCost "parkCost")) "profile accounts for all admission reserves"
  let previewPack := output / "Game.preview"
  let functions ← (← previewPack.walkDir).filterM fun p => return p.extension == some "mcfunction" && !(← p.isDir)
  let bodies ← functions.mapM IO.FS.readFile
  let minimum ← stat t "minimumRequired"
  check (bodies.any (·.contains s!"matches {minimum}.. run return run function preview:zz_oria/task/budget-error"))
    "runtime wake guard uses the reported minimum"
  for region in regions do
    let charged ← stat region "workCost"
    let park ← IO.ofExcept (region.getObjValAs? String "park")
    check (bodies.any (fun body => body.contains s!"matches {charged}.. run return run function {park}" &&
        body.contains s!"remove #task.fuel preview.oria {charged}"))
      "reported work charge appears in its own admission and debit"

private def checkJsonUpdates (dir source click zip : FilePath) : IO Unit := do
  let edited ← IO.FS.readFile source
  IO.FS.writeFile source (edited.replace "\"click\"" "\"click.json/child\"")
  build dir #["build", ":datapack"]
  check (← (click / "child.json").pathExists) "a resource file can become a directory between builds"
  IO.FS.writeFile source edited
  build dir #["build", ":datapack"]
  check ((← stat (← readJson click) "version") == 2) "an owned subtree can become a file"
  IO.FS.writeFile source ((← IO.FS.readFile source).replace "  json \"advancement\" \"click\" (ResourceData.mk 2)\n" "")
  build dir #["build", ":datapack"]
  check (!(← click.pathExists)) "removed JSON resources leave the loose pack"
  build dir #["build", ":datapackZip"]
  let archiveInventory ← IO.Process.output { cmd := "python3", args := #["-I", "-m", "zipfile", "-l", zip.toString] }
  check (archiveInventory.exitCode == 0 && !(archiveInventory.stdout.contains "advancement/click.json")) "removed JSON leaves the archive"

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (.userError "usage: LakeBuild.lean <consumer-project>")
  let dir : FilePath := dir
  let output := dir / ".lake/build/datapacks/Game.Pack"
  let pack := output / "Game.game"
  let zipDir := dir / ".lake/build/datapack-zips/Game.Pack"
  let zip := zipDir / "Game.game.zip"
  let home := pack / "data/consumer/function/home.mcfunction"
  let away := pack / "data/consumer/function/away.mcfunction"
  let metadata := pack / "pack.mcmeta"
  let reports := dir / ".lake/build/datapack-reports/Game.Pack"
  let report := reports / "Game.game.report.json"
  let click := pack / "data/consumer/advancement/click.json"
  build dir #["update"]
  build dir #["build", ":datapackReport"]
  check ((← report.pathExists) && !(← metadata.pathExists) && !(← zip.pathExists)) "reports have an independent destination"
  build dir #["build", "+Game.Pack:datapackZip"]
  check (← zip.pathExists) "the ZIP facet exports the declaration as an installable file"
  check (!(← metadata.pathExists)) "ZIP export is independent of the directory facet"
  build dir #["build"]
  check (← home.pathExists) "default library facet exports the private pack declaration"
  let preview := zipDir / "Game.preview.zip"
  check ((← stat (← readJson click) "version") == 1) "a derived encoder supplies the advancement JSON"
  check (← (pack / "data/minecraft/tags/block/shared.json").pathExists) "explicit resource namespaces are preserved"
  checkProfile (← readJson report) pack
  checkRegions reports output
  let txt := reports / "Game.game.report.txt"
  IO.FS.removeFile txt
  build dir #["build", "Game:datapackReport"]
  check (← txt.pathExists) "a missing report rebuilds independently"
  checkZip zip pack
  checkZip preview (output / "Game.preview")
  let archive ← IO.FS.readBinFile zip
  let zipTime := (← zip.metadata).modified
  build dir #["build", ":datapackZip"]
  check ((← zip.metadata).modified == zipTime) "cached ZIP preserves its timestamp"
  IO.FS.removeFile zip
  build dir #["build", "Game:datapackZip"]
  check ((← IO.FS.readBinFile zip) == archive) "a missing ZIP rebuilds byte-for-byte"
  build dir #["build", "+Game.Pack:datapackZip"] "store"
  checkZip zip pack "store"
  let files ← contents output
  check (files.size >= 6) "the pack includes its imported named-call dependency and callback files"
  let time := (← metadata.metadata).modified
  build dir #["build"]
  check ((← metadata.metadata).modified == time) "an unchanged build preserves generated files"

  IO.FS.removeFile home
  build dir #["build", "+Game.Pack:datapack"]
  check (← home.pathExists) "a missing generated file is restored"

  let shared := dir / "Game/Shared.lean"
  IO.FS.writeFile shared ((← IO.FS.readFile shared).replace "n + 1" "n + 2")
  build dir #["build", "+Game.Pack:datapack"]
  check ((← contents output) != files) "an imported definition change updates the compiled pack"

  let source := dir / "Game/Pack.lean"
  let original ← IO.FS.readFile source
  IO.FS.writeFile source ((original.replace "entry \"home\"" "entry \"away\"").replace "ResourceData.mk 1" "ResourceData.mk 2")
  let extra := pack / "notes.txt"
  IO.FS.writeFile extra "application-owned file\n"
  build dir #["build"]
  check ((← stat (← readJson click) "version") == 2) "JSON updates are written incrementally"
  checkJsonUpdates dir source click zip
  check (← away.pathExists) "a changed entry is exported"
  check (!(← home.pathExists)) "the previous generated entry is removed"
  check ((← IO.FS.readFile extra) == "application-owned file\n") "other output files are preserved"

  IO.FS.writeFile source ((original.replace "@[datapack]\n" "").replace "@[datapack_spec]\n" "")
  build dir #["build", ":datapack"]
  check (!(← metadata.pathExists)) "removing a pack declaration removes its generated metadata"
  check ((← contents output).isEmpty) "the module's output inventory follows its current declarations"
  check (← extra.pathExists) "other files survive removal of a pack declaration"
  let extraZip := zipDir / "application.zip"
  IO.FS.writeFile extraZip "application owned"
  build dir #["build", ":datapackZip"]
  check (!(← zip.pathExists) && !(← preview.pathExists)) "removed declarations retire their archives"
  let userNote := reports / "notes.txt"
  IO.FS.writeFile userNote "consumer\n"
  build dir #["build", ":datapackReport"]
  check (!(← report.pathExists) && !(← txt.pathExists) && (← userNote.pathExists)) "only retired report files are removed"
  check (← extraZip.pathExists) "unmanaged archives are preserved"
  IO.println "Lake consumer acceptance passed"
