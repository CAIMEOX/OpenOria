module

import Oria.Proofs.TypedNbt

example : Oria.Nbt.Access (Oria.Val Int32) Oria.Proofs.TypedNbt.State (Array Int32) :=
  Oria.Proofs.TypedNbt.State.Nbt.input

example (s : Oria.Proofs.TypedNbt.State) :
    Oria.Nbt.FromNbt.fromNbt (Oria.Nbt.ToNbt.toNbt s) = Except.ok s :=
  Oria.Nbt.Repr.roundTrip s

public def main (args : List String) : IO Unit := do
  match args with
  | [destination] => Oria.Proofs.TypedNbt.specimen.artifact.writeTo destination
  | [destination, "stack"] => Oria.Proofs.TypedNbt.allStack.artifact.writeTo destination
  | [] =>
      let artifact := Oria.Proofs.Fixtures.Memory.forwardArtifact.artifact
      if artifact.files.any (fun f => f.contents.splitOn "\n" |>.any fun line =>
          line.contains "data get storage" && line.contains "\"values\"[" && line.endsWith " 1") then
        throw (.userError "forwarded typed NBT read remains in the final datapack")
      if artifact.files.any (fun f => f.contents.splitOn "\n" |>.any fun line =>
          line.contains "data get storage" && line.endsWith "\"values\"") then
        throw (.userError "cleared list length was read back from storage")
      if artifact.files.any (fun f => f.contents.splitOn "\n" |>.any fun line =>
          line.contains "data get storage" && line.endsWith "\"nbt_input\" 1") then
        throw (.userError "root numeric conversion stages the snapshot before reading it")
      unless artifact.files.any (·.contents.contains "set compute default integer") do
        throw (.userError "register-backed I32 writes must use native score providers")
      for artifact in [Oria.Proofs.TypedNbt.specimen.artifact, Oria.Proofs.TypedNbt.allStack.artifact] do
        let queries := artifact.files.toList.flatMap (fun f => f.contents.splitOn "\n") |>.filter
          (fun line => line.contains "data get storage" && line.contains ":documents \"rows\"[" &&
            line.contains "\"values\"[]")
        unless queries.any (fun line => !line.startsWith "$" && line.contains "[{\"owner\":\"other\"}]") do
          throw (.userError "static compound filter must be an inline native query")
        unless queries.any (fun line => line.startsWith "$" && (line.splitOn "$(").length == 2) do
          throw (.userError "global query with one dynamic filter must use exactly one macro field")
        IO.FS.withTempDir fun dir => artifact.writeTo (dir / "pack")
  | _ => throw (.userError "usage: lake exe typed-nbt-artifact-test [directory [stack]]")
