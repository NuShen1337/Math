import Theoretical.Hierarchy.Toda.TodaBatchAdviceModel
import Theoretical.Hierarchy.Toda.TodaPaddedBatch
import Theoretical.Hierarchy.Advice.RawParityConstructedAffine
import Theoretical.Hierarchy.Advice.RawParityAmplifiedAdvice

namespace NPOracle.TodaExistential.Timed.PaddedBatch

open RawSATBatch BinaryResidue BinaryIrreducible LocalArithmetization BatchAdvice
  RawParityWitnessVerifierTM BitOracleTime BitOracleCount

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth

variable (A : PolynomialSATBatchDecision)

private theorem parity_eq : characteristic parityLanguage = wordCircuitParity := by
  funext w
  rw [Bool.eq_iff_iff]
  exact @decide_eq_true_iff (parityLanguage w) (Classical.propDecidable _)

theorem amplified_error (hA : Accurate A) (n h : Nat) (hh : 0 < h) (w : List Bool)
    (hw : w.length ≤ parityCoordinateWordBound n h) :
    let N := parityCoordinateWordBound n h
    let sim := amplified A N n h
    eventCount (ParityRepeatTape n h (A.coins.eval N)) (fun r =>
      sim.output w r (fun i => circuitSATBit (sim.query w r i)) ≠ wordCircuitParity w) ≤
      Fintype.card (ParityRepeatTape n h (A.coins.eval N)) / parityErrorDenominator n h := by
  let N := parityCoordinateWordBound n h
  let budget := parityErrorDenominator n h
  let R := (simulator A N).repeat (amplificationCopies budget)
  have pos : 0 < budget := by unfold budget parityErrorDenominator; positivity
  have bound (t : ParityRepeatTape n h (A.coins.eval N)) (i : Fin (parityRepeats n h * slots A N)) :
      (R.query w t i).length ≤ width A N := by
    let u : Fin (parityRepeats n h) × Fin (slots A N) := finProdFinEquiv.symm i
    exact query_bound A N w hw (t u.1) u.2
  have hgood := error A N (L := parityLanguage) 3 (by rw [parity_eq]; exact hA) w hw
  rw [parity_eq] at hgood
  have eq (t : ParityRepeatTape n h (A.coins.eval N)) :=
    typed_batch_output R (width A N) w t (bound t)
  change eventCount (ParityRepeatTape n h (A.coins.eval N))
    (fun t => (R.typed (width A N)).output w t
      (fun i => circuitSATBit ((R.typed (width A N)).query w t i)) ≠ wordCircuitParity w) ≤ _
  simp_rw [eq]
  exact repeat_output_budget (simulator A N) w (wordCircuitParity w) budget pos answerBit hgood

private theorem threshold_bound {n w k q threshold : Nat}
    (queries : Transcript n → Fin k → Fin q → BooleanCircuit w)
    (response : Transcript n → Fin k → Transcript q → Bool)
    (ok : ∀ x guess, (∃ mask assignments, checkSATCertificates (queries x) (response x)
      threshold guess mask assignments = true) ↔ guess = wordCircuitParity (List.ofFn x)) :
    threshold ≤ k * q := by
  classical
  let x : Transcript n := fun _ => false
  obtain ⟨mask,witness⟩ := (ok x _).mpr rfl
  have count := ((check_sat_certificate_iff _ _ _ _ mask).mp witness).2.1
  have bound (P : Fin k × Fin q → Prop) : eventCount _ P ≤ Fintype.card (Fin k × Fin q) :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_univ : _)
  have card : yesCount mask ≤ Fintype.card (Fin k × Fin q) := bound _
  simpa using count.trans card

theorem selected (hA : Accurate A) (n : Nat) : SelectedAdvice A n := by
  let h := selectedParityFieldWidth n
  let N := limit n
  let d := degreeBound (parityConstraints n)
  let k := adviceTapeCount n (positions A n)
  let T := ParityRepeatTape n h (A.coins.eval N)
  obtain ⟨m,hm,hirr,hnodes,hnz⟩ := selected_parity_field n
  let : Fact (Irreducible (monicCandidate h m)) := ⟨hirr⟩
  let : DecidableEq (Residue m) := Classical.decEq _
  obtain ⟨e,coords,he,hspec⟩ := quotient_coordinates_exist m
  let : Fintype (Residue m) := Fintype.ofEquiv _ e
  let nodes := e ∘ selectedParityNodes n
  have hh : 0 < h := BinarySumCheckField.width_pos _ _
  have nz (i : Fin (d+1)) : nodes i ≠ 0 := by
    rw [show nodes i = quotientValue m (selectedParityNodes n i) from he _]
    exact hnz i
  have positive : 0 < parityRepeats n h * slots A N := by
    unfold parityRepeats amplificationCopies parityErrorDenominator slots
    positivity
  let budget := parityErrorDenominator n h
  let errors := Fintype.card T / budget
  have fits : 100 * (d+1) * (h * errors) ≤ Fintype.card T := by
    have e : 100 * (d+1) * (h * errors) = errors * budget := by
      unfold budget parityErrorDenominator d
      ac_rfl
    rw [e]
    exact Nat.div_mul_le_self _ _
  obtain ⟨samples,threshold,correct⟩ := parity_affine_sat_advice_local n m hh positive e he coords hspec
    nodes (e.injective.comp hnodes) nz (amplified A N n h) errors
    (fun point i => amplified_error A hA n h hh _ (parity_coordinate_word_bound n m hh e he coords hspec _ i)) fits
  have small : threshold ≤ k * positions A n := threshold_bound _ _ correct
  refine ⟨m,hm,⟨hirr⟩,e,he,⟨fun j => (e.symm ∘ (samples j).1,(samples j).2),
    ⟨threshold,Nat.lt_succ_of_le small⟩⟩,?_⟩
  have restore (j : Fin k) :
      (e ∘ (e.symm ∘ (samples j).1),(samples j).2) = samples j := by
    rw [← Function.comp_assoc,Equiv.self_comp_symm,Function.id_comp]
  simp only [Evidence,Prod.exists,checkRow,restore]
  exact correct

theorem parity_advice (h : InBPPNPBatch parityLanguage) :
    ∃ A : PolynomialSATBatchDecision, Accurate A ∧ ∀ n, SelectedAdvice A n := by
  obtain ⟨A,hA⟩ := batch_np_iff_sat.mp h
  rw [parity_eq] at hA
  exact ⟨A,hA,selected A hA⟩

end NPOracle.TodaExistential.Timed.PaddedBatch
