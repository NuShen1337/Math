import Audit.PaperRoots
import LeanExport.Basic

/-! Export only the selected theorems and their transitive dependencies.
The checker receives an explicit allowlist and rejects every other axiom. -/

open Lean DimensionAudit

private def findChecker : IO System.FilePath := do
  let exe := ("nanoda_bin" : System.FilePath).addExtension System.FilePath.exeExtension
  let dir ← IO.currentDir
  let cache := (".lake" : System.FilePath) / "nanoda" / "bin" / exe
  let bd := dir / ".." / ".." / "Boundary-Domains"
  for path in [dir / cache, bd / cache, (← findSysroot) / "bin" / exe] do
    if ← path.pathExists then return path
  throw <| IO.userError "Install nanoda in .lake/nanoda or pass the checker path as argument two."

private def replay (env : Environment) (selected : Array Name) (checker : System.FilePath) :
    IO Unit := do
  if selected.isEmpty then throw <| IO.userError "Empty replay selection"
  for n in selected do
    unless (env.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Expected a theorem at {n}"
  IO.println s!"Exporting {selected.size} roots and their dependencies to {checker}"
  (← IO.getStdout).flush
  IO.FS.withTempFile fun out path => do
    IO.withStdout (IO.FS.Stream.ofHandle out) do
      LeanExport.dumpEnv env (some (selected ++ permitted).toList) []
    out.flush
    IO.FS.withTempFile fun cfg file => do
      cfg.putStr <| (Json.mkObj [
        ("export_file_path", toJson path.toString),
        ("use_stdin", toJson false),
        ("permitted_axioms", toJson (permitted.map Name.toString)),
        ("unpermitted_axiom_hard_error", toJson true),
        ("nat_extension", toJson true),
        ("string_extension", toJson true),
        ("stack_size_bytes", toJson (268435456 : Nat)),
        ("num_threads", toJson (1 : Nat)),
        ("pp_to_stdout", toJson true),
        ("print_success_message", toJson true)
      ]).compress
      cfg.flush
      let child ← IO.Process.spawn {
        cmd := checker.toString
        args := #[file.toString]
        stdin := .null
      }
      let exitCode ← child.wait
      unless exitCode == 0 do
        throw <| IO.userError s!"nanoda exited with code {exitCode}"
      IO.println s!"NANODA_PASS {selected.size} roots"

def main (args : List String) : IO Unit := do
  if args.length > 2 then throw <| IO.userError "Pass a group and an optional checker path."
  let checker ← match args[1]? with
    | some p => pure (System.FilePath.mk p)
    | none => findChecker
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Solution }] {}
  let selected ← match args.headD "all" with
    | "all" => pure (allTheorems env)
    | "paper" => pure paper
    | "theoretical" => pure theory
    | "statement" => pure statement
    | "challenge" => pure questions
    | _ => throw <| IO.userError "Expected all, paper, theoretical, statement or challenge"
  for n in paper ++ theory ++ statement do
    unless (env.find? n).any (·.isTheorem) && localModule (owner env n) do
      throw <| IO.userError s!"Missing local theorem {n}"
  let ns := selected.foldl (fun s n => s.insert n) ({} : NameSet)
  if args.headD "all" == "all" then
    for n in paper ++ theory ++ statement do
      unless ns.contains n do throw <| IO.userError s!"Replay skipped {n}"
  replay env selected checker
