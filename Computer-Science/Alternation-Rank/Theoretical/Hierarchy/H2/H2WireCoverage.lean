import Theoretical.Hierarchy.H2.H2SampledAssignment

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks ThresholdEncoding

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

namespace Family

variable {w d : Nat}

/-- Only input wires which occur in the serialized formula affect its
value. In particular, witness padding adds no constraints. -/
def wires : UnboundedFormula (Fin w) → Finset (Fin w)
  | .literal _ => ∅
  | .input i => {i}
  | .neg p => wires p
  | .all ps | .any ps => Finset.univ.biUnion fun i => wires (ps i)

theorem agree_on_wires (p : UnboundedFormula (Fin w)) (x y : Transcript w)
    (eq : ∀ i ∈ wires p, x i = y i) : p.eval x = p.eval y := by
  induction p with
  | literal => rfl
  | input i => exact eq i (by simp [wires])
  | neg p ih => exact congrArg Bool.not (ih eq)
  | all ps ih =>
    have h (i) := ih i fun j hj => eq j (by
      rw [wires]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩)
    exact Bool.eq_iff_iff.mpr (by simp only [UnboundedFormula.eval_all, h])
  | any ps ih =>
    have h (i) := ih i fun j hj => eq j (by
      rw [wires]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩)
    exact Bool.eq_iff_iff.mpr (by simp only [UnboundedFormula.eval_any, h])

private def cost (S : Finset (Fin w)) := ∑ i ∈ S, (i.val + 4)

private theorem union_cost {j : Nat} (ps : Fin j → UnboundedFormula (Fin w))
    (ih : ∀ i, cost (wires (ps i)) ≤ (encodeFormula (ps i)).length) (l : List (Fin j)) :
    cost (l.toFinset.biUnion fun i => wires (ps i)) ≤
      (l.flatMap fun i => encodeFormula (ps i)).length := by
  induction l with
  | nil => simp [cost]
  | cons i l tail =>
    rw [List.toFinset_cons, Finset.biUnion_insert, List.flatMap_cons, List.length_append]
    refine le_trans ?_ (Nat.add_le_add (ih i) tail)
    have e := Finset.sum_union_inter (s₁ := wires (ps i))
      (s₂ := l.toFinset.biUnion fun k => wires (ps k)) (f := fun a => a.val + 4)
    exact (Nat.le_add_right _ _).trans_eq e

private theorem wire_cost (p : UnboundedFormula (Fin w)) : cost (wires p) ≤ (encodeFormula p).length := by
  induction p with
  | literal => simp [wires, cost]
  | input i => simp [wires, cost, encodeFormula, unary_length]
  | neg p ih =>
    rw [wires, encodeFormula, List.length_append]
    exact ih.trans (Nat.le_add_left _ _)
  | @all j ps ih | @any j ps ih =>
    have h := union_cost ps ih (List.finRange j)
    rw [List.toFinset_finRange] at h
    rw [wires, encodeFormula, List.length_append]
    exact h.trans (Nat.le_add_left _ _)

theorem cost_lower (S : Finset (Fin w)) : S.card * (S.card + 7) ≤ 2 * ∑ i ∈ S, (i.val + 4) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S lt step =>
    have ha : a ∉ S := fun h => lt_irrefl a (lt a h)
    have count : S.card ≤ a.val := by
      rw [← Finset.card_range a.val]
      exact Finset.card_le_card_of_injOn Fin.val
        (fun i hi => Finset.mem_range.mpr (lt i hi)) (fun _ _ _ _ h => Fin.ext h)
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    nlinarith

theorem wire_limit (p : UnboundedFormula (Fin w)) :
    (wires p).card * ((wires p).card + 7) ≤ 2 * (encodeFormula p).length :=
  (cost_lower _).trans (Nat.mul_le_mul_left _ (wire_cost p))

/-- Overwriting the constrained coordinates with a satisfying partial
assignment gives an injection if the discarded bits are also saved. -/
theorem density_of_subcube (V : Transcript w → Prop) (S : Finset (Fin w))
    (x : Transcript w) (ok : ∀ y : Transcript w, (∀ i ∈ S, y i = x i) → V y) :
    2 ^ w ≤ 2 ^ S.card * eventCount _ V := by
  classical
  let fix := fun y : Transcript w => fun i => if i ∈ S then x i else y i
  let f := fun y : Transcript w =>
    ((fun i : S => y i.val), (⟨fix y, ok _ fun _ hi => ite_eq_left hi⟩ : {v // V v}))
  have inj : Function.Injective f := by
    intro a b h
    funext i
    by_cases hi : i ∈ S
    · exact congrFun (congrArg Prod.fst h) ⟨i, hi⟩
    · have eq : fix a = fix b := congrArg (fun z => z.2.val) h
      simpa [fix, hi] using congrFun eq i
  have size := Fintype.card_le_of_injective f inj
  rw [eventCount_card, Nat.card_eq_fintype_card]
  simpa only [Transcript, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_coe] using size

theorem padded_subcube (q : List Bool) (fits : q.length ≤ w)
    (sat : ∃ y, (paddedCircuit w q).eval y = true) :
    ∃ (S : Finset (Fin w)) (x : Transcript w), S.card * (S.card + 9) ≤ 2 * q.length ∧
      ∀ y : Transcript w, (∀ i ∈ S, y i = x i) → (paddedCircuit w q).eval y = true := by
  obtain ⟨x, hx⟩ := sat
  cases h : SATQueryCertificate.read q with
  | none => simp [paddedCircuit, h] at hx
  | some u =>
    have le : u.width ≤ w := by
      rw [read_exact h, SATQueryCertificate.encode, List.length_append, unary_length] at fits
      omega
    let S := (wires u.formula).image fun i => i.castLE le
    have card : S.card = (wires u.formula).card :=
      Finset.card_image_of_injective _ (fun _ _ e => Fin.ext (congrArg (@Fin.val w) e))
    refine ⟨S, x, ?_, fun y he => ?_⟩
    · rw [card, read_exact h, SATQueryCertificate.encode, List.length_append, unary_length]
      have index : (wires u.formula).card ≤ u.width := by
        simpa only [Fintype.card_fin] using (wires u.formula).card_le_univ
      nlinarith [wire_limit u.formula]
    · simp only [paddedCircuit, h, dite_eq_left le, BooleanCircuit.eval_ofFormula,
        UnboundedFormula.rename_inputs_eval] at hx ⊢
      exact (agree_on_wires u.formula _ _ (fun i hi =>
        he _ (Finset.mem_image_of_mem _ hi))).trans hx

def inputLimit (w : Nat) := (Nat.sqrt (8 * w + 81) - 9) / 2

theorem padded_density (q : List Bool) (fits : q.length ≤ w)
    (sat : ∃ y, (paddedCircuit w q).eval y = true) :
    2 ^ w ≤ 2 ^ inputLimit q.length *
      eventCount _ (fun y => (paddedCircuit w q).eval y = true) := by
  obtain ⟨S, x, small, ok⟩ := padded_subcube q fits sat
  have sq : 2 * S.card + 9 ≤ Nat.sqrt (8 * q.length + 81) :=
    Nat.le_sqrt.mpr (by nlinarith)
  refine (density_of_subcube _ S x ok).trans (Nat.mul_le_mul_right _ ?_)
  exact Nat.pow_le_pow_right (by decide) (by unfold inputLimit; omega)

variable (A : PolynomialSATBatchDecision) {n : Nat}

theorem sampled_input_rate (k : Nat)
    (limitInputs : ∀ z : Index A n, (∃ y, valid A z y) →
      inputLimit (occurrence A n (fun _ => true) z.1 z.2).length ≤ k) :
    (sampled A).rate n (2 ^ k) := by
  classical
  apply sampled_rate
  intro R sat _
  rw [eventCount_pair (fun t : Index A n × Assignment A n => R t.1 ∧ valid A t.1 t.2),
    Finset.mul_sum, eventCount, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h : R z
  · simp only [h, ite_true, mul_one, true_and]
    have d := padded_density _ (size A n (fun _ => true) z.1 z.2) (sat z h)
    exact d.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (limitInputs z (sat z h))))
  · simp [h, eventCount]

/-- Without any density promise, sampling loses one factor of two for
each distinct input the encoded formula could mention. -/
theorem sampled_sqrt_rate (n : Nat) : (sampled A).rate n (2 ^ inputLimit (width A (limit n))) := by
  refine sampled_input_rate A _ fun z _ => ?_
  have le := size A n (fun _ => true) z.1 z.2
  unfold inputLimit
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.sqrt_le_sqrt (by omega)) _)

end Family
end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

namespace NPOracle.H2Closure

open BitOracleTime RawSATBatch TodaExistential.Timed BitOracleCount
open PaddedBatch PaddedBatch.Uniform PaddedBatch.Uniform.Search

theorem parity_wire_rate (h : InBPPNPBatch parityLanguage) :
    ∃ A : PolynomialSATBatchDecision, Accurate A ∧
      ∀ n, (Family.sampled A).rate n (2 ^ Family.inputLimit (width A (limit n))) := by
  obtain ⟨A, acc, _⟩ := parity_advice h
  exact ⟨A, acc, Family.sampled_sqrt_rate A⟩

end NPOracle.H2Closure
