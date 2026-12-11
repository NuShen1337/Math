import Audit.ScalarRoots
import Audit.TheoreticalRoots

/-! Replay the audited theorem roots and their dependencies in nanoda. -/
open Lean

private structure ProofGroup where
  label : String
  modules : Array String
  roots : Array Name
  stackMiB : Nat

private def scalar : ProofGroup :=
  ⟨"scalar", #["Solution"], Audit.comparedTheorems ++ Audit.profileTheorems, 64⟩

private def theoretical : ProofGroup :=
  ⟨"theoretical", #["Audit.TheoreticalSource", "Audit.CircuitBounds"],
    (Audit.sourceTheorems ++ Audit.theoreticalPaperTheorems ++ Audit.circuitBoundTheorems).eraseDups.toArray, 256⟩

private def axiomNames : Array String := #["propext", "Quot.sound", "Classical.choice"]

private def exportProofs (exporter : System.FilePath) (group : ProofGroup)
    (destination : IO.FS.Handle) : IO Unit := do
  let process ← IO.Process.spawn {
    cmd := exporter.toString
    args := group.modules ++ #["--"] ++ group.roots.map Name.toString
    stdin := .null
    stdout := .piped
  }
  try
    repeat
      let chunk ← process.stdout.read (1024 * 1024)
      if chunk.isEmpty then break
      destination.write chunk
    destination.flush
  catch error =>
    process.kill
    let _ ← process.wait
    throw error
  let code ← process.wait
  unless code == 0 do
    throw <| IO.userError s!"leanexport failed for {group.label} (exit {code})"

private def checkGroup (exporter checker : System.FilePath) (group : ProofGroup) : IO Unit := do
  if group.roots.isEmpty then throw <| IO.userError s!"No proof roots for {group.label}"
  IO.println s!"Exporting {group.roots.size} {group.label} theorem roots and their dependencies"
  (← IO.getStdout).flush
  IO.FS.withTempFile fun exportHandle exportPath => do
    exportProofs exporter group exportHandle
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
    | [] => pure #[scalar, theoretical]
    | ["scalar"] => pure #[scalar]
    | ["theoretical"] => pure #[theoretical]
    | _ => throw <| IO.userError "Usage: lake env lean --run Audit/CheckNanoda.lean [scalar|theoretical]"
  let bin := (← findSysroot) / "bin"
  let exporter := (bin / "leanexport").addExtension System.FilePath.exeExtension
  let name := ("nanoda_bin" : System.FilePath).addExtension System.FilePath.exeExtension
  let cached := (← IO.currentDir) / ".lake" / "nanoda" / "bin" / name
  let checker ← if ← cached.pathExists then pure cached else pure (bin / name)
  for binary in #[exporter, checker] do
    unless ← binary.pathExists do
      throw <| IO.userError s!"The pinned Lean toolchain does not provide {binary}"
  IO.println s!"Checking with {checker}"
  for group in groups do
    checkGroup exporter checker group
