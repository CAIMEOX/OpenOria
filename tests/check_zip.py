"""Compare a consumer's ZIP with an independently exported loose datapack."""
import sys
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZIP_STORED, ZipFile

archive, directory, mode = sys.argv[1:]
root = Path(directory)
expected = {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()}
with ZipFile(archive) as pack:
    assert "pack.mcmeta" in expected
    assert sorted(pack.namelist()) == sorted(expected)
    for entry in pack.infolist():
        assert pack.read(entry) == (root / entry.filename).read_bytes()
        assert entry.compress_type == (ZIP_STORED if mode == "store" else ZIP_DEFLATED)
