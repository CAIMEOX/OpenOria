module

import Oria.Proofs.Fixtures.ScoreTables

open Oria.Datapack Oria.Proofs.Fixtures.ScoreTables

private def check (ns : String) (a : Artifact) : IO Unit := do
  let root := "data/" ++ ns ++ "/function/"
  for p in ["update", "advance", "observe", "zz_oria/load"] do
    unless a.files.any (fun f => f.path.toString == root ++ p ++ ".mcfunction") do
      throw (.userError s!"{ns}: missing function {p}")
  let body := a.files.filter fun f => f.path.toString.startsWith (root ++ "zz_oria/m")
  unless body.any (fun f => f.contents.contains ("#g." ++ ns ++ ":buffer/lanes:0")) do
    throw (.userError s!"{ns}: the user program does not read the first managed lane")
  unless body.any (fun f => f.contents.contains ("scoreboard players set #g." ++ ns ++ ":buffer/lanes:2 " ++ ns ++ ".oria 19")) do
    throw (.userError s!"{ns}: the disjoint write did not forward a known lane into its destination")
  if body.any (fun f => f.contents.contains ("#g." ++ ns ++ ":") && f.contents.contains "execute store success") then
    throw (.userError s!"{ns}: total score operations capture a native failure receipt")

public def main (args : List String) : IO Unit := do
  match args with
  | [directory, "128"] => wide.artifact.writeTo directory
  | [directory, "8"] => narrow.artifact.writeTo directory
  | [directory, "6"] => stack.artifact.writeTo directory
  | [] =>
    check "scores_128" wide.artifact
    check "scores_8" narrow.artifact
    check "scores_6" stack.artifact
  | _ => throw (.userError "usage: lake exe score-table-artifact-test [directory (128|8|6)]")
