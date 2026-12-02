import Lean

/-!
# Rebuild the fixed-progression Mertens theorem from source

Run from an initialized Lake environment with Lean 4.33.1 and mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. The companion's pinned
environment suffices. The three paths are absolute. The output directory
may be new. Existing modules are always recompiled.

```sh
git clone https://github.com/sushaan-k/erdos-straus-lean.git "$upstream"
git -C "$upstream" checkout --detach f6c99eaaca6ec7a7226a7a16bef1cd2b09e36660
lake env lean --run "$code/ReserveMertensBuild.lean" "$upstream" "$code" "$out"
```

The input is the `erdos-straus-lean` formalization of the paper by Sushaan
Kandukoori, Shrikrishna Ramesh and Pranava Kumar. Its upstream `LICENSE`
is Apache License 2.0. The upstream README credits the earlier BV proof
in `subfish-zhou/goldbach-lean` (9d4c3a4, Copyright 2026 UyNewNas) and
`AlexKontorovich/PrimeNumberTheoremAnd`, also under Apache License 2.0.
This runner uses the unchanged upstream files.
-/

namespace ReserveMertensBuild

open System

private def revision := "f6c99eaaca6ec7a7226a7a16bef1cd2b09e36660"

private def run (args : IO.Process.SpawnArgs) : IO String := do
  let result ← IO.Process.output args
  if result.exitCode != 0 then
    throw <| IO.userError s!"{args.cmd} exited with {result.exitCode}\n{result.stdout}{result.stderr}"
  return result.stdout

private def compile (source output : FilePath) (leanPath name : String)
    (checkWarnings := false) : IO String := do
  let stem := FilePath.mk (name.replace "." "/")
  let file := source / stem.withExtension "lean"
  let obj := output / stem.withExtension "olean"
  if let some dir := obj.parent then IO.FS.createDirAll dir
  let flags := if checkWarnings then #["-DwarningAsError=true"] else #[]
  run { cmd := "lean", args := flags ++ #["-R", source.toString, "-o", obj.toString, file.toString],
        env := #[("LEAN_PATH", some leanPath)] }

private partial def buildTree (source output : FilePath) (leanPath name : String)
    (done : List String) : IO (List String) := do
  if done.contains name then return done
  let file := source / (FilePath.mk (name.replace "." "/")).withExtension "lean"
  let contents ← IO.FS.readFile file
  let mut built := done
  for line in contents.splitOn "\n" do
    let words := (line.trimAscii.toString.splitOn " ").filter (· != "")
    match words with
    | ["import", dep] | ["public", "import", dep] =>
      if dep.startsWith "ErdosStraus." then
        built ← buildTree source output leanPath dep built
    | _ => pure ()
  let _ ← compile source output leanPath name
  IO.println s!"checked {name}"
  return name :: built

def build (source code output : FilePath) : IO Unit := do
  let actual ← run { cmd := "git", args := #["-C", source.toString, "rev-parse", "HEAD"] }
  unless actual.trimAscii.toString == revision do
    throw <| IO.userError s!"Expected upstream revision {revision}, got {actual}"
  let _ ← run { cmd := "git", args := #["-C", source.toString, "diff", "--exit-code", "HEAD", "--", "ErdosStraus"] }
  IO.FS.createDirAll output
  let inherited ← IO.getEnv "LEAN_PATH"
  let leanPath := SearchPath.toString (output :: SearchPath.parse (inherited.getD ""))
  let built ← buildTree source output leanPath "ErdosStraus.Estimates.ReciprocalPrimes" []
  unless built.length == 52 do
    throw <| IO.userError s!"Expected 52 pinned upstream modules, got {built.length}"
  for name in ["ReserveMertens", "ReserveMertensAP", "ReserveMertensProduct"] do
    let report ← compile code output leanPath name true
    IO.print report
  IO.println s!"Checked {built.length} upstream modules and three companion modules."

end ReserveMertensBuild

def main (args : List String) : IO Unit := do
  match args with
  | [src, code, out] => ReserveMertensBuild.build (← IO.FS.realPath src) (← IO.FS.realPath code) out
  | _ => throw <| IO.userError "Usage: ReserveMertensBuild <upstream> <code> <output>"
