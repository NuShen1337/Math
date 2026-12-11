import Theoretical.Hierarchy.Toda.TodaCircuitWordModel
import Theoretical.Hierarchy.Toda.TodaWord
import Theoretical.Hierarchy.Advice.ParityBatchOneQueryResources

namespace NPOracle.TodaExistential.Word

open Quantifiers ParityBatchOneQuery ThresholdEncoding

theorem depth_extend (g : Nat) (qs : Quantifiers) : depth (extend g qs) = depth qs + 1 := by
  induction qs <;> simp_all [extend, depth, Nat.add_assoc]

private theorem width_extend (g : Nat) (qs : Quantifiers) :
    (order (extend g qs)).width = (order qs).width + g := by
  induction qs with
  | done => simp [extend, order, Numbering.join, Numbering.empty, Numbering.fin]
  | existsBits n rest ih | forallBits n rest ih =>
    change n + (order (extend g rest)).width = n + (order rest).width + g
    rw [ih, Nat.add_assoc]

private theorem header_extend (g : Nat) (qs : Quantifiers) :
    (header (extend g qs)).length = (header qs).length + g + 2 := by
  induction qs <;> simp_all [extend, header] <;> omega

private theorem earlier_eval {g : Nat} (qs : Quantifiers) (a : Assignments qs) (t : Transcript g) (i : Inputs qs) :
    valuation (extend g qs) (complete g qs a t) (earlier g qs i) = valuation qs a i := by
  induction qs with
  | done => exact i.elim
  | existsBits n rest ih | forallBits n rest ih =>
    rcases i with j | j
    · rfl
    · exact ih a.2 j

private theorem later_eval {g : Nat} (qs : Quantifiers) (a : Assignments qs) (t : Transcript g) (i : Fin g) :
    valuation (extend g qs) (complete g qs a t) (later g qs i) = t i := by
  induction qs with
  | done => rfl
  | existsBits n rest ih | forallBits n rest ih => exact ih a.2

private theorem true_extend (g : Nat) (qs : Quantifiers)
    (p : Assignments (extend g qs) → Bool) (f : Assignments qs → Bool)
    (h : ∀ a, (∃ t, p (complete g qs a t) = true) ↔ f a = true) :
    trueFor (extend g qs) p = trueFor qs f := by
  induction qs with
  | done =>
    apply Bool.eq_iff_iff.mpr
    simp only [extend, trueFor]
    exact (@decide_eq_true_iff _ (Classical.propDecidable _)).trans (h ())
  | existsBits n rest ih | forallBits n rest ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [extend, trueFor, decide_eq_true_eq]
    first | apply exists_congr | apply forall_congr'
    intro x
    exact Iff.of_eq (congrArg (· = true)
      (ih (fun a => p (x, a)) (fun a => f (x, a)) (fun a => h (x, a))))

private theorem trace_wires (qs : Quantifiers) (a : Assignments qs) {g : Nat} (t : Transcript g) :
    (fun i => flat (extend g qs) (complete g qs a t) (traceWire qs g i)) = Fin.append (flat qs a) t := by
  funext i
  obtain ⟨j | j, rfl⟩ := (finSumFinEquiv (m := (order qs).width) (n := g)).surjective i
  · rw [finSumFinEquiv_apply_left, Fin.append_left]
    simp only [traceWire, flat, Function.comp_apply, Equiv.symm_apply_apply,
      finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, earlier_eval]
  · rw [finSumFinEquiv_apply_right, Fin.append_right]
    simp only [traceWire, flat, Function.comp_apply, Equiv.symm_apply_apply,
      finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, later_eval]

private theorem exists_trace {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    (∃ t : Transcript C.gateCount, (validTraceFormula C).eval (Fin.append x t) = true) ↔ C.eval x = true := by
  have h (t : Transcript C.gateCount) : (validTraceFormula C).eval (Fin.append x t) = true ↔
      Fin.append x t C.output = true ∧ C.Runs x (Fin.append x t) := by
    rw [trace_formula_correct]
    simp only [Fin.append_left]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hout, hv⟩ := (h t).mp ht
    rw [BooleanCircuit.eval, C.runs_unique _ (C.values_run x) hv]
    exact hout
  · intro hx
    let v := C.values x C.gateCount le_rfl
    let t := fun i : Fin C.gateCount => v (i.natAdd n)
    have eq : Fin.append x t = v := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        exact ((C.values_run x).1 j).symm
      · exact Fin.append_right x t j
    refine ⟨t, (h t).mpr ?_⟩
    rw [eq]
    exact ⟨hx, C.values_run x⟩

/-- Gate sharing costs a single quantified bit per gate. The new block
is inside every original quantifier, so it may depend on the entire assignment. -/
theorem circuit_truth (qs : Quantifiers) (C : BooleanCircuit (order qs).width) :
    truth (depth qs + 1) (encode (fromCircuit qs C)) = trueFor qs (fun a => C.eval (flat qs a)) := by
  rw [← depth_extend C.gateCount qs]
  have hd : depth (extend C.gateCount qs) = depth (fromCircuit qs C).qs := rfl
  rw [hd, truth_encode]
  apply true_extend
  intro a
  rw [← exists_trace]
  refine exists_congr fun t => ?_
  change (UnboundedFormula.renameInputs (order (extend C.gateCount qs)).index.symm
    ((validTraceFormula C).renameInputs (traceWire qs C.gateCount))).eval
    (valuation (extend C.gateCount qs) (complete C.gateCount qs a t)) = true ↔ _
  rw [UnboundedFormula.rename_inputs_eval, UnboundedFormula.rename_inputs_eval, ← trace_wires]
  rfl

theorem circuit_length (qs : Quantifiers) (C : BooleanCircuit (order qs).width) :
    (encode (fromCircuit qs C)).length ≤ (header qs).length + C.gateCount + 2 +
      (5 + ((order qs).width + C.gateCount)) * (3 + 7 * C.gateCount + 2 * C.formulaNodes) := by
  simp only [encode, fromCircuit, List.length_append, header_extend]
  apply Nat.add_le_add_left
  have hb := (formula_lengths ((validTraceFormula C).renameInputs (traceWire qs C.gateCount))).2
  rw [UnboundedFormula.rename_inputs_size, trace_formula_size] at hb
  exact (Nat.le_succ _).trans (hb.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left (width_extend _ _).le _)))

end NPOracle.TodaExistential.Word
