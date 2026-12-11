import Theoretical.Hierarchy.Advice.AdaptiveSATBlocks
import Theoretical.Machines.Core.GeneratedSATWitnessTM

namespace NPOracle.AdaptiveSATBlocks

open Turing StateTransition SATQueryCertificate

/-- An individual clause of the three-block matrix is checked on finite
tapes, using just the history of the relevant repetition and the supplied
fixed-width witness. The time bound is independent of the occurrence. -/
theorem verify_uniform_occurrence (G : Generator) (coins calls : Polynomial Nat) (input : List Bool) :
    let s := uniformLayout G coins calls input.length
    ∀ (tapes : Tapes s) (i : Fin s.slots) (past : History i) (a : Transcript s.witness),
      let place := finProdFinEquiv.symm i
      let program := frame input (tapeWord (tapes place.1))
      let h := List.ofFn (repeatedHistory i past)
      ∃ c, Nonempty (EvalsToInTime (GeneratedSATWitnessTM.machine G).step
        (GeneratedSATWitnessTM.start G (frame program h) (List.ofFn a)) (some c)
        ((GeneratedSATWitnessTM.clock G).eval (4 * input.length + 2 * s.coins + s.calls + 3))) ∧
        c.l = none ∧ (c.stk (.inr PaddedSATWitnessTM.results)).headD false =
          verify s (uniformQuery G coins calls input) tapes i past a := by
  dsimp only
  intro tapes i past a
  let s := uniformLayout G coins calls input.length
  let p : Fin s.copies × Fin s.calls := finProdFinEquiv.symm i
  let tape := tapes p.1
  let program := frame input (tapeWord tape)
  let h := List.ofFn (repeatedHistory i past)
  have fits : (G.query program h).length ≤ s.witness :=
    uniform_query_bound G coins calls input tape p.2 (repeatedHistory i past)
  obtain ⟨c, ⟨run⟩, halt, result⟩ := GeneratedSATWitnessTM.run_generated_witness G program h fits a
  have length : (frame program h).length ≤ 4 * input.length + 2 * s.coins + s.calls + 3 := by
    simp only [program, h, frame, List.length_append, List.length_ofFn, tapeWord, ThresholdEncoding.unary_length]
    change (input.length + 1 + input.length + s.coins) + 1 +
      (input.length + 1 + input.length + s.coins) + p.2.val ≤ 4 * input.length + 2 * s.coins + s.calls + 3
    have bound := p.2.isLt
    omega
  have clock := RawSATBatch.nat_polynomial_eval_monotone (GeneratedSATWitnessTM.clock G) length
  exact ⟨c, ⟨⟨run.toEvalsTo, run.steps_le_m.trans clock⟩⟩, halt, result⟩

end NPOracle.AdaptiveSATBlocks
