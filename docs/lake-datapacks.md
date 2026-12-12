# Building datapacks with Lake

Oria registers a `datapack` facet for modules, libraries, and packages. Lake builds the
selected Lean modules, then exports their pack declarations.
Source imports determine the compilation dependencies. The exporter reads each module's
own declarations, including private declarations.

## A downstream project

Use the Lean version in Oria's `lean-toolchain`. A project can depend on Oria with an
ordinary TOML configuration:

```toml
name = "my-game"
defaultTargets = ["Game"]

[[require]]
name = "oria"
git = "https://github.com/CAIMEOX/OpenOria.git"
rev = "main"

[[lean_lib]]
name = "Game"
defaultFacets = ["datapack"]
```

Place the program in `Game/Pack.lean`:

```lean
module

import Oria
import Oria.Datapack
meta import Oria
meta import Oria.Datapack

namespace Game

open Oria Oria.Std Oria.Datapack

@[mcfunction]
def announce : Prog (Tellraw.grade .all).handled Unit :=
  (Tellraw.text .all "Welcome!").ignore

@[datapack_spec]
def game : Spec := build { ns := "my_game" } do
  onLoad announce.ref
```

Import it from `Game.lean`:

```lean
module
import Game.Pack
```

Run:

```bash
lake update
lake build
```

The installable datapack directory is
`.lake/build/datapacks/Game.Pack/Game.game/`. Copy that directory into a world's
`datapacks/` directory. Resource names inside it come from `Spec.settings.ns` and the
registered public entries; the output folder name identifies the Lean declaration.
Multiple declarations in one module receive separate output directories.

## Installable ZIPs

```bash
lake build :datapackZip
```

Copy `.lake/build/datapack-zips/Game.Pack/Game.game.zip` directly into the world's
`datapacks/`. Each declaration produces a separate ZIP with `pack.mcmeta` at its
root. Archive export writes the checked artifact bytes directly and atomically replaces
the completed file. Fixed entry order, timestamps and permissions give repeatable
bytes with the same compressor. The directory and ZIP facets have separate inventories.

The ZIP writer uses Python 3's standard `zipfile` module (`python3`, or `ORIA_PYTHON`).
The default is Deflate level 6. Use `ORIA_ZIP_COMPRESSION=store lake build :datapackZip`
for an uncompressed ZIP; the choice is part of Lake's build trace. Directory export
requires only the Lean toolchain.

## Editor checks and native export

`@[datapack_spec]` checks the type of a closed `Datapack.Spec` during elaboration.
The Lean editor checks the declaration and its imports. The native exporter
validates the complete Oria dependency graph and generates the pack when you
request a Lake datapack facet. A native driver can also call
`Oria.Datapack.compileModule` from `Oria.Datapack.Export` under `lake exe`, then
write the artifact to its own destination.

`@[datapack]` generates a `game.artifact` constant that Lean code can use directly.
The attribute evaluates the specification, runs the Oria compiler, and quotes
the artifact every time Lean elaborates that declaration. A dedicated pack
library can load native compiler code for this work:

```lean
lean_lib GamePack where
  roots := #[`Game.Pack]
  dynlibs := #[`@Qq/Qq:shared, `@oria/Oria:shared]
```

Load Qq before Oria so that both sets of interpreter symbols are available.
Lake builds the shared libraries on demand. Lean can also build missing or stale
imports when a file is opened. Run a regular `lake build` with the default Lean
facets to prepare those imports for editor sessions.

## Compile-time profiles

```bash
lake build +Game.Pack:datapackReport
# Also available as Game:datapackReport and :datapackReport.
```

Profiles live in `.lake/build/datapack-reports/Game.Pack/`. Each declaration produces
`<name>.report.txt` and `<name>.report.json`. The report facet has its own inventory and
trace. It evaluates the registered specification in the import environment and runs
`Datapack.compileWithReport`. Normal compilation projects the artifact from the same
lowering without forcing the report's allocation and final-file census. `@[datapack]`
quotes the rendered `Artifact` with `ToExpr`; the source `Spec`, including its Lean JSON
values, is evaluated by the existing typed evaluator. Profiles stay outside compiled
declaration constants, installable pack directories and ZIPs.

The first table counts final public, internal plain and macro function files, command
lines, JSON resources and UTF-8 bytes (file contents only). Source rows are ordered by
physical command count then spill slots. A shared helper is counted once, under its
surviving identity; a spliced body belongs to its final file. Bootstrap, runtime and
routing functions without a source owner are counted in the separate runtime bucket.
Saved words are static obligations across call sites, not an execution count.
The task table orders yield-free regions by descending work charge and includes their
park paths and reserves. Use these bounds to choose a slice budget, and native
measurements to find the cost of a particular input.

### Number provider costs

The JSON report's `providers.entries` lists every [typed number provider](datapack-builder.md#number-providers)
by decreasing expanded node count, then by output file. `providers.total` sums one
copy of each definition and records the maximum depth. `providers.opaqueCount`
counts native JSON files in the two number provider registries. The text report
shows up to 20 of the largest trees and up to 20 opportunities to save storage reads.

An operator counts once plus the work of each operand. An explicit fallback
contributes its whole tree even though the game evaluates it conditionally.
Named references count as leaves. A random site counts once regardless of the
number of draws. Command quotas, invocation frequency and elapsed time are
separate measurements.

Each `repetition` describes the highest ranked repeated operation in one definition.
`firstPath` follows zero-based child indices from the root. For example, `[2, 0]`
means the first child of the third operand. Child order follows the operation's
operands, such as left then right, or the order of the `inputs` array. With
`k` occurrences and `r` storage reads in one copy, sharing would remove
`(k - 1) × r - k` reads after accounting for the replacement reads. It would add
one write. Candidates are ranked by net reads saved, then by operations saved.

Check that reads stay stable, intermediate results are finite, and failure behavior
is preserved before sharing. A top-level float computation can normalize a
nonfinite result to zero before the next operation sees it. Oria leaves evaluation
boundaries explicit and skips suggestions for sampling, external references and
conditional fallbacks. `Calc.summarize` counts the temporary and named writes
actually requested by a calculation.

For an untagged specification or an alternative budget, invoke the exporter in
the consumer's Lake environment (using the built `oria-export` executable):

```bash
lake env oria-export Game.Pack .lake/my-report --report --spec Game.game --register-budget 8
```

A directory or ZIP export can likewise select an explicit specification or budget.
The default facets use each declaration's configured register budget.

## Selecting a build

| Command | Selection |
| --- | --- |
| `lake build +Game.Pack:datapack` | Declarations in one module. |
| `lake build Game:datapack` | Declarations in the library's selected modules. |
| `lake build :datapack` | Declarations in the root package's Lean libraries. |
| `lake build +Game.Pack:datapackZip`, `Game:datapackZip`, or `:datapackZip` | ZIPs at module, library, or package scope. |
| `lake build` | The package's default targets and each library's default facets. |

The module and library forms also work with a library's ordinary default facets. Add
`defaultFacets = ["datapack"]` to make datapack export part of a bare `lake build`.
Each package owns its output under its configured build directory, including when Oria
is a Git or local-path dependency. Declarations in imported modules are exported by those
modules' own facets.

## Incremental output

Lake traces the module's Lean artifacts and the Oria exporter. Repeating an unchanged
build preserves generated file timestamps. Changes to imported code rebuild the affected
module and its datapacks. A missing generated file also causes export to run again.

Each module's output directory contains a `manifest.json` inventory. Updating a pack
replaces its generated files and removes previous files that are absent from the new
artifact. Removing a declaration removes its generated files. Files outside this inventory
are preserved. The installable pack is the declaration's subdirectory, while the inventory
and Lake trace remain in the module's output directory.

`Artifact.writeTo` exports to a new or empty directory. `Artifact.writeZip` writes an
archive from an artifact, including when a native application invokes the compiler
explicitly. Lake's facets manage incremental output separately.

## Acceptance

`scripts/lake-test` builds an independent consumer package through the public Lake commands.
It checks initial export, private declarations, cached builds, imported-definition changes,
missing-file recovery, renamed entries, JSON creation, edits and removal, report accounting against installed files, and
declaration removal. It compares ZIP entries
byte-for-byte with loose exports and checks both compression modes. These filesystem and
build-system behaviors complement the compiler's typed certificates.

The implementation uses [Lake's custom facet facilities](https://github.com/leanprover/lean4/blob/v4.36.0-rc2/src/lake/README.md#defining-new-facets)
and the same executable-backed module-facet pattern as
[doc-gen4](https://github.com/leanprover/doc-gen4/blob/v4.36.0-rc2/lakefile.lean).
