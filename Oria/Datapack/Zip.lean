module

public import Oria.Datapack.Artifact
import Lean.Data.Json.FromToJson.Basic

namespace Oria.Datapack

public inductive ZipCompression where
  | deflate
  | store

/-- Compression policy for command-line exports; the programmatic default is Deflate. -/
public def ZipCompression.configured : IO ZipCompression := do
  match (← IO.getEnv "ORIA_ZIP_COMPRESSION").getD "deflate" with
  | "deflate" => return .deflate
  | "store" => return .store
  | _ => throw (.userError "ORIA_ZIP_COMPRESSION must be deflate or store")

/- Lake's archive helper produces tar archives. Python's standard zipfile writer accepts
in-memory entries, so exporting a ZIP needs neither a loose datapack nor a custom encoder. -/
private def zipWriter := r#"
import json, os, sys, tempfile, zipfile
from pathlib import Path
out = Path(sys.argv[1])
method = zipfile.ZIP_STORED if sys.argv[2] == 'store' else zipfile.ZIP_DEFLATED
entries = json.load(sys.stdin.buffer)
out.parent.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
    staging = Path(tmp) / 'pack.zip'
    with zipfile.ZipFile(staging, 'w') as archive:
        for path, text in entries:
            info = zipfile.ZipInfo(path, (1980, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, text.encode('utf-8'), compress_type=method,
                             compresslevel=6 if method == zipfile.ZIP_DEFLATED else None)
    os.replace(staging, out)
"#

/-- Write a reproducible installable ZIP, atomically replacing the destination file
after all entries have been written. Only archive export requires Python 3. -/
public def Artifact.writeZip (a : Artifact) (out : System.FilePath)
    (compression : ZipCompression := .deflate) : IO Unit := do
  let entries := a.files.map fun f => ("/".intercalate f.path.components, f.contents)
  let mode := match compression with | .deflate => "deflate" | .store => "store"
  let python := (← IO.getEnv "ORIA_PYTHON").getD "python3"
  discard <| IO.Process.run {cmd := python, args := #["-I", "-c", zipWriter, out.toString, mode]}
    (some (Lean.toJson entries).compress)

end Oria.Datapack
