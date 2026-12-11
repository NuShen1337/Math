import Audit.PaperRoots
import Audit.TheoreticalRoots
import LeanExport.Basic

/-! Replay the audited theorem roots and their transitive dependencies in nanoda. -/
open Lean

private structure ProofGroup where
  label : String
  roots : Array Name
  stackMiB : Nat

private def axiomNames : Array String := #["propext", "Quot.sound", "Classical.choice"]

private def checkGroup (checker : System.FilePath) (env : Environment) (group : ProofGroup) : IO Unit := do
  if group.roots.isEmpty then throw <| IO.userError s!"No proof roots for {group.label}"
  IO.println s!"Exporting {group.roots.size} {group.label} theorem roots and their dependencies"
  (← IO.getStdout).flush
  IO.FS.withTempFile fun exportHandle exportPath => do
    exportHandle.flush
    let names := group.roots.toList ++ axiomNames.toList.map String.toName
    IO.withStdout (IO.FS.Stream.ofHandle exportHandle) do
      LeanExport.dumpEnv env (some names) []
    exportHandle.flush
    IO.FS.withTempFile fun config configPath => do
      config.putStr <| (Json.mkObj [
        ("export_file_path", toJson exportPath.toString),
        ("use_stdin", toJson false),
        ("permitted_axioms", toJson axiomNames),
        ("unpermitted_axiom_hard_error", toJson true),
        ("nat_extension", toJson true),
        ("string_extension", toJson true),
        ("num_threads", toJson (1 : Nat)),
        ("stack_size_bytes", toJson (group.stackMiB * 1024 * 1024)),
        ("pp_to_stdout", toJson true),
        ("print_success_message", toJson true)
      ]).compress
      config.flush
      let checkerProcess ← IO.Process.spawn {
        cmd := checker.toString
        args := #[configPath.toString]
        stdin := .null
      }
      let code ← checkerProcess.wait
      unless code == 0 do
        throw <| IO.userError s!"nanoda rejected {group.label} (exit {code})"
      IO.println s!"NANODA_PASS: {group.label}, {group.roots.size} theorem roots"
      (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  let groups ← match args with
    | [] => pure #[
        ⟨"paper", Audit.paperTheorems, 128⟩,
        ⟨"theoretical", Audit.theoreticalTheorems, 256⟩
      ]
    | ["paper"] => pure #[⟨"paper", Audit.paperTheorems, 128⟩]
    | ["theoretical"] => pure #[⟨"theoretical", Audit.theoreticalTheorems, 256⟩]
    | ["all"] => pure #[⟨"all", Audit.paperTheorems ++ Audit.theoreticalTheorems, 256⟩]
    | _ => throw <| IO.userError "Usage: lake env lean --run Audit/CheckNanoda.lean [paper|theoretical|all]"
  let bin := (← findSysroot) / "bin"
  let name := ("nanoda_bin" : System.FilePath).addExtension System.FilePath.exeExtension
  let cached := (← IO.currentDir) / ".lake" / "nanoda" / "bin" / name
  let checker ← if ← cached.pathExists then pure cached else pure (bin / name)
  unless ← checker.pathExists do
    throw <| IO.userError s!"Cannot find {checker}"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Solution }] {}
  IO.println s!"Checking with {checker}"
  for group in groups do
    checkGroup checker env group
