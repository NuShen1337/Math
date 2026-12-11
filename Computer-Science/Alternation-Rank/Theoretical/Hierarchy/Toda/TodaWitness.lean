import Theoretical.Hierarchy.Toda.TodaWitnessModel
import Theoretical.Hierarchy.Toda.TodaHierarchy
import Theoretical.Machines.SAT.SATQueryCertificate
import Theoretical.Machines.BitOracle.BitOracleCount

namespace NPOracle.TodaExistential.Timed

open Polynomial ParityBatchOneQuery BinaryResidue ThresholdEncoding ActualRankEncoding
open BitOracleTime BitOracleCount

namespace WitnessProblem

variable (P : WitnessProblem)

theorem predicate_eval (ht : P.Total) (w : List Bool) (x : Transcript (P.witness.eval w.length)) :
    (P.predicate w).eval x = true ↔ P.Accepts w x := by
  refine ⟨fun h => ?_, fun h => P.verifier.circuit_eval _ _ _ _ h⟩
  obtain ⟨b, hb⟩ := ht w x
  have h₀ : (P.predicate w).eval x = b := P.verifier.circuit_eval _ _ _ _ hb
  have eq := h₀.symm.trans h
  rw [eq] at hb
  exact hb

theorem formula_count (ht : P.Total) (w : List Bool) :
    eventCount (Transcript (P.formula w).width) (fun x => (P.formula w).formula.eval x = true) = P.count w := by
  refine (trace_count (P.predicate w)).trans ?_
  exact congrArg (eventCount _) (funext fun x => propext (P.predicate_eval ht w x))

theorem count_exact (ht : P.Total) (w : List Bool) :
    TodaCountLift.exactCount (P.countWord w) = P.count w := by
  rw [countWord, TodaCountLift.exactCount, read_parity_circuit_encode]
  change eventCount _ (fun x => (BooleanCircuit.ofFormula (P.formula w).formula).eval x = true) = _
  simp only [BooleanCircuit.eval_ofFormula]
  exact P.formula_count ht w

theorem parity_exact (ht : P.Total) (w : List Bool) :
    characteristic parityLanguage (P.countWord w) = (P.count w % 2 == 1) := by
  rw [← count_to_parity, P.count_exact ht]

private theorem positive {A : Type} [Fintype A] (f : A → Prop) : 0 < eventCount A f ↔ ∃ a, f a := by
  classical
  simp [eventCount, Finset.card_pos, Finset.Nonempty]

theorem sat_exact (ht : P.Total) (w : List Bool) :
    CircuitSATGeneratorTM.SAT (P.satWord w) ↔ P.language w := by
  rw [SATQueryCertificate.sat_iff_read, satWord, SATQueryCertificate.read_encode]
  refine Iff.trans (b := ∃ x : Transcript (P.formula w).width, (P.formula w).formula.eval x = true) ?_ ?_
  · constructor
    · rintro ⟨q, he, hq⟩
      cases he
      exact hq
    · exact fun h => ⟨_, rfl, h⟩
  rw [← positive, P.formula_count ht]
  exact positive (P.Accepts w)

theorem words_length (w : List Bool) :
    (P.satWord w).length ≤ P.lengthBound.eval w.length ∧
    (P.countWord w).length ≤ P.lengthBound.eval w.length := by
  let n := P.witness.eval w.length
  let g := (P.predicate w).gateCount
  have hg : g = P.description.gates.eval w.length := P.description.gates_eval w
  have hn : (P.predicate w).formulaNodes ≤ g * P.verifier.gateMax :=
    P.verifier.circuit_nodes _ _ _
  have hf := (formula_lengths (validTraceFormula (P.predicate w))).2
  rw [trace_formula_size] at hf
  have hs : (encodeFormula (P.formula w).formula).length + 1 ≤ (5 + (n + g)) *
      (3 + 7 * g + 2 * (g * P.verifier.gateMax)) := by
    refine hf.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _))
  have hsat : (P.satWord w).length = n + g + 1 + (encodeFormula (P.formula w).formula).length := by
    simp only [satWord, SATQueryCertificate.encode, List.length_append, unary_length]
    rfl
  have hcount : (P.countWord w).length = n + g + 1 +
      (n + g + 3 + (encodeFormula (P.formula w).formula).length) := by
    simp only [countWord, encodeParityCircuit, List.length_append, unary_length, encodeOfFormula_length]
    rfl
  rw [hsat, hcount]
  simp only [lengthBound, eval_add, eval_mul, eval_ofNat, eval_C, ← hg]
  unfold n at *
  omega

private theorem single_flat (n : Nat) (x : Transcript n) :
    Word.flat (.existsBits n .done) (x, ()) = x := by
  funext i
  let qs := Quantifiers.existsBits n .done
  have h : (Word.order qs).index (.inl i) = i := rfl
  have he : (Word.order qs).index.symm i = .inl i := (Word.order qs).index.symm_apply_eq.mpr h.symm
  change Quantifiers.valuation qs (x, ()) ((Word.order qs).index.symm i) = _
  rw [he]
  rfl

theorem defines (ht : P.Total) : P.description.Defines P.language := by
  refine ⟨ht, fun w => ?_⟩
  let n := P.witness.eval w.length
  apply Bool.eq_iff_iff.mpr
  change (@decide (∃ x : Transcript n, P.description.accepts w (x, ()) = true)
    (Classical.propDecidable _) = true) ↔ (@decide (P.language w) (Classical.propDecidable _) = true)
  rw [@decide_eq_true_iff _ (Classical.propDecidable _), @decide_eq_true_iff _ (Classical.propDecidable _)]
  unfold language
  refine exists_congr fun x => ?_
  change @decide (P.Accepts w (Word.flat (.existsBits n .done) (x, ()))) (Classical.propDecidable _) = true ↔ P.Accepts w x
  rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
  erw [single_flat]

end WitnessProblem

theorem np_in_ph (L : List Bool → Prop) (h : InNP L) : InPH L := by
  obtain ⟨P, ht, rfl⟩ := h
  exact ⟨P.description, P.defines ht⟩

theorem sharp_parsimonious (f : List Bool → Nat) (h : InSharpP f) :
    ∃ P : WitnessProblem, P.Total ∧ ∀ w : List Bool,
      (P.countWord w).length ≤ P.lengthBound.eval w.length ∧
      TodaCountLift.exactCount (P.countWord w) = f w ∧
      characteristic parityLanguage (P.countWord w) = (f w % 2 == 1) := by
  obtain ⟨P, ht, rfl⟩ := h
  exact ⟨P, ht, fun w => ⟨(P.words_length w).2, P.count_exact ht w, P.parity_exact ht w⟩⟩

end NPOracle.TodaExistential.Timed
