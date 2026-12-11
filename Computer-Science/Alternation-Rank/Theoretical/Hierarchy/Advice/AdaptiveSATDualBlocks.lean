import Theoretical.Hierarchy.Advice.AdaptiveSATBlocks

namespace NPOracle.AdaptiveSATBlocks

open BatchAdvice SATQueryCertificate

/-- The same polynomial block sizes work in both directions. In the
universal-first formula the matrix uses the complementing output machine. -/
theorem generated_dual_binary_blocks (G : Generator) (coins calls : Polynomial Nat) (input : List Bool) :
    let s := uniformLayout G coins calls input.length
    let query := uniformQuery G coins calls input
    ∀ (out : Output s) (answer : Bool),
      3 * eventCount (Tape s.coins) (fun tape =>
        out tape (run (fun i past => CircuitSATGeneratorTM.SAT (query tape i past))) ≠ answer) ≤
        Fintype.card (Tape s.coins) →
      ((∃ first : Transcript s.firstSize, ∀ second : Transcript s.secondSize, ∃ third : Transcript s.thirdSize,
        check s query out first second third = true) ↔ answer = true) ∧
      ((∀ first : Transcript s.firstSize, ∃ second : Transcript s.secondSize, ∀ third : Transcript s.thirdSize,
        check s query (fun tape x => !(out tape x)) first second third = false) ↔ answer = true) := by
  classical
  dsimp only
  intro out answer error
  refine ⟨generated_raw_sat_three_binary_blocks G coins calls input out answer error, ?_⟩
  let s := uniformLayout G coins calls input.length
  let query := uniformQuery G coins calls input
  let complement : Output s := fun tape x => !(out tape x)
  have bad : (fun tape => complement tape (run (fun i past => CircuitSATGeneratorTM.SAT (query tape i past))) ≠ !answer) =
      fun tape => out tape (run (fun i past => CircuitSATGeneratorTM.SAT (query tape i past))) ≠ answer := by
    funext tape
    apply propext
    dsimp only [complement]
    cases answer <;> cases out tape (run (fun i past => CircuitSATGeneratorTM.SAT (query tape i past))) <;> decide
  have errorComplement : 3 * eventCount (Tape s.coins) (fun tape =>
      complement tape (run (fun i past => CircuitSATGeneratorTM.SAT (query tape i past))) ≠ !answer) ≤
      Fintype.card (Tape s.coins) := by rw [bad]; exact error
  have negative := generated_raw_sat_three_binary_blocks G coins calls input complement (!answer) errorComplement
  have dual := not_congr negative
  simpa only [not_exists, not_forall, Bool.not_eq_true, Bool.not_eq_false, Bool.not_eq_true'] using dual

end NPOracle.AdaptiveSATBlocks
