import Theoretical.Hierarchy.Advice.UniformParityBlocks
import Theoretical.Hierarchy.Advice.UniformParityMatrixTime

namespace NPOracle.RawParityWitnessVerifierTM.UniformCheck

open BinaryResidue BitEmit SATQueryCertificate TodaExistential.Timed OracleDecision
  LocalArithmetization BitOracleTime BitOracleCount

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

open AdaptiveSATBlocks

attribute [local irreducible] coins slots degreeBound

/-- All nonuniform input to this two-block test is now public checker
randomness. An existential challenger cannot choose the random tape. -/
theorem fixed_matrix (h : InBPPNPBatch parityLanguage) :
    ∃ (P : AdviceTable) (cap : Polynomial Nat), P.Correct parityLanguage ∧ Covers cap.eval ∧
      MatrixClock P cap.eval ∧
    ∀ n, ∃ t : Transcript (publicBits P (cap.eval n) n),
    ∀ (w : List Bool) (e : w.length = n) (b : Bool),
      Accepted P (cap.eval n) w b (e.symm ▸ t) ↔ b = wordCircuitParity w := by
  obtain ⟨P,cap,ok,good,works⟩ := combined h
  refine ⟨P,cap,ok,good,matrix_clock P cap,fun n => ?_⟩
  obtain ⟨ts,hts⟩ := works n
  obtain ⟨t,eq⟩ := table_onto _ _ ts
  refine ⟨t,fun w e b => ?_⟩
  subst n
  have hs := hts w rfl b
  rw [accepted_iff,eq]
  exact hs

/-- On the correct answer, for every public tape string there is a
first block that survives every attempt to show a conflict. -/
theorem always_accepts {P : AdviceTable} {cap : Polynomial Nat}
    (ok : P.Correct parityLanguage) (good : Covers cap.eval) (w : List Bool)
    (t : Transcript (publicBits P (cap.eval w.length) w.length)) :
    Accepted P (cap.eval w.length) w (wordCircuitParity w) t := by
  obtain ⟨a,ha⟩ := AdviceTable.exists_exact ok (cap.eval w.length)
  rw [accepted_iff]
  exact ⟨a,all_true P ha w (good w).1 (good w).2 _⟩

end NPOracle.RawParityWitnessVerifierTM.UniformCheck
