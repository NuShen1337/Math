import Theoretical.Hierarchy.H2.H2PolarityClock

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Polarity

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert SemanticGraph ActualRankEncoding ThresholdEncoding

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {w n : Nat}

private def marks (neg : Bool) : UnboundedFormula (Fin w) → Finset (Fin w × Bool)
  | .literal _ => ∅
  | .input i => {(i,neg)}
  | .neg p => marks (!neg) p
  | .all ps | .any ps => Finset.univ.biUnion fun i => marks neg (ps i)

private theorem marked (neg : Bool) (p : UnboundedFormula (Fin w)) (j : Fin w) :
    ((j,false) ∈ marks neg p ↔ (formulaPolarity neg p j).1 = true) ∧
    ((j,true) ∈ marks neg p ↔ (formulaPolarity neg p j).2 = true) := by
  induction p generalizing neg with
  | literal => simp [marks, formulaPolarity]
  | input i =>
    by_cases eq : i = j
    · subst i
      cases neg <;> simp [marks, formulaPolarity]
    simp [marks, formulaPolarity, eq, Ne.symm eq]
  | neg p ih => exact ih (!neg)
  | @all k ps ih | @any k ps ih =>
    have pos (i : Fin k) := (ih i neg).1
    have neg' (i : Fin k) := (ih i neg).2
    simp [marks, formulaPolarity, pos, neg']

private def weight (s : Finset (Fin w × Bool)) := ∑ i ∈ s, (i.1.val + 4)

private theorem join_cost {k : Nat} (ps : Fin k → UnboundedFormula (Fin w)) (neg : Bool)
    (ih : ∀ i, weight (marks neg (ps i)) ≤ (encodeFormula (ps i)).length)
    (l : List (Fin k)) :
    weight (l.toFinset.biUnion fun i => marks neg (ps i)) ≤
      (l.flatMap fun i => encodeFormula (ps i)).length := by
  induction l with
  | nil => simp [weight]
  | cons i l tail =>
    rw [List.toFinset_cons, Finset.biUnion_insert, List.flatMap_cons, List.length_append]
    have e := Finset.sum_union_inter (s₁ := marks neg (ps i))
      (s₂ := l.toFinset.biUnion fun j => marks neg (ps j)) (f := fun a => a.1.val + 4)
    exact (Nat.le_add_right _ _).trans (e.trans_le (Nat.add_le_add (ih i) tail))

private theorem weight_le (p : UnboundedFormula (Fin w)) (neg : Bool) :
    weight (marks neg p) ≤ (encodeFormula p).length := by
  induction p generalizing neg with
  | literal => simp [marks, weight]
  | input i => simp [marks, weight, encodeFormula, unary_length]
  | neg p ih =>
    rw [marks, encodeFormula, List.length_append]
    exact (ih _).trans (Nat.le_add_left _ _)
  | @all k ps ih | @any k ps ih =>
    have h := join_cost ps neg (fun i => ih i neg) (List.finRange k)
    rw [List.toFinset_finRange] at h
    rw [marks, encodeFormula, List.length_append]
    exact h.trans (Nat.le_add_left _ _)

/-- Each mixed input index must be encoded at least twice, once
with each sign. The header also pays for the input width. -/
theorem count_bound (q : List Bool) : count q * (count q + 8) ≤ q.length := by
  cases e : SATQueryCertificate.read q with
  | none => simp [count, e]
  | some u =>
    let s := mixed u.formula
    have sub : s ×ˢ (Finset.univ : Finset Bool) ⊆ marks false u.formula := by
      rintro ⟨j,b⟩ hj
      have h := (Finset.mem_filter.mp (Finset.mem_product.mp hj).1).2
      cases b
      · exact (marked false _ j).1.mpr h.1
      · exact (marked false _ j).2.mpr h.2
    have h : 2 * ∑ i ∈ s, (i.val + 4) ≤ weight (marks false u.formula) := by
      apply le_trans (b := weight (s ×ˢ (Finset.univ : Finset Bool)))
      · simp [weight, Finset.sum_product, two_mul, Finset.sum_add_distrib]
        omega
      exact Finset.sum_le_sum_of_subset sub
    have cost := (Family.cost_lower s).trans (h.trans (weight_le _ false))
    have hw : s.card ≤ u.width := by simpa using s.card_le_univ
    rw [count, e, read_exact e, SATQueryCertificate.encode, List.length_append, unary_length]
    change s.card * (s.card + 8) ≤ _
    nlinarith

def limitMixed (q : Nat) := Nat.sqrt (q + 16) - 4

theorem count_le (q : List Bool) {b : Nat} (le : q.length ≤ b) :
    count q ≤ limitMixed b := by
  have h : count q + 4 ≤ Nat.sqrt (b + 16) := Nat.le_sqrt.mpr (by nlinarith [count_bound q])
  unfold limitMixed
  omega

variable (A : PolynomialSATBatchDecision)

def sharpen (G : Family A) : Family A where
  bits := G.bits
  length := G.length
  generate n a k q u := complete q (G.generate n a k q u)
  timed hn x hx r hr i hi k hk a ha := complete_timed (width_writer A (limit_writer hn))
    (occurrence_writer A hn x hx r hr i hi k hk) _ (G.timed hn x hx r hr i hi k hk a ha)

abbrev queryAt (z : Index A n) := occurrence A n (fun _ => true) z.1 z.2

theorem keeps (G : Family A) (z : Index A n) (a : G.Key n) (hit : G.covers a z) :
    (sharpen A G).covers a z :=
  preserves (queryAt A z) (size A n _ z.1 z.2) _ hit

def program := sharpen A (Family.sampled A)

open H2Closure.FirstAssignment (offset)

private theorem individual (q : List Bool) (r : Transcript w) (le : q.length ≤ w)
    (sat : ∃ y, (paddedCircuit w q).eval y = true) :
    2 ^ w ≤ 2 ^ count q * eventCount (Transcript w)
      (fun a => (paddedCircuit w q).eval (complete q (offset a r)) = true) := by
  obtain ⟨eq, works⟩ := subcube q le sat
  obtain ⟨x, ok⟩ := sat
  rw [← eq]
  apply Family.density_of_subcube _ (tracked w q) (offset x r)
  intro a ha
  apply works x ok
  intro j hj
  simp only [offset, ha j hj]
  simp

theorem pointwise (z : Index A n) (sat : ∃ x, valid A z x) :
    2 ^ width A (limit n) ≤ 2 ^ count (queryAt A z) *
      eventCount (Assignment A n) (fun a => (program A).covers a z) := by
  let r := Family.preference A z.2 (queryAt A z) (view A (fun _ => true) z.1 z.2)
  simp only [Family.covers, Family.propose, program, sharpen, Family.sampled, valid]
  exact individual (queryAt A z) r (size A n _ z.1 z.2) sat

theorem shared_of_density (R S : Index A n → Prop) (sub : ∀ z, S z → R z)
    (works : Assignment A n → Index A n → Prop) {p : Nat}
    (bound : ∀ z, S z → 2 ^ width A (limit n) ≤ p * eventCount _ (fun a => works a z)) :
    ∃ a, eventCount _ S ≤ p * eventCount _ (fun z => R z ∧ works a z) := by
  classical
  let hit := fun t : Assignment A n × Index A n => R t.2 ∧ works t.1 t.2
  let H := fun a => eventCount _ (fun z => hit (a,z))
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ H Finset.univ_nonempty
  have h : eventCount _ hit ≤ 2 ^ width A (limit n) * H a := by
    rw [eventCount_pair]
    exact (Finset.sum_le_sum fun i hi => ha _ hi).trans_eq (by simp)
  refine ⟨a, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ width A (limit n))
  rw [mul_left_comm]
  refine le_trans ?_ (Nat.mul_le_mul_left p h)
  rw [eventCount, Finset.card_filter, Finset.mul_sum,
    ← eventCount_equiv (Equiv.prodComm _ _) hit, eventCount_pair, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : S z
  · have le := bound z hz
    simpa only [hit, Equiv.prodComm_apply, Prod.swap, hz, sub z hz, ite_true, mul_one, true_and] using le
  simp [hz]

/-- A lower bound for a subset of the residual suffices. In particular,
large formulas elsewhere in the row impose no cost on this estimate. -/
theorem shared (R S : Index A n → Prop) (sub : ∀ z, S z → R z)
    (sat : ∀ z, S z → ∃ x, valid A z x) {p : Nat}
    (bound : ∀ z, S z → 2 ^ count (queryAt A z) ≤ p) :
    ∃ a : (program A).Key n, eventCount _ S ≤
      p * eventCount _ (fun z => R z ∧ (program A).covers a z) :=
  shared_of_density A R S sub (program A).covers fun z hz =>
    (pointwise A z (sat z hz)).trans (Nat.mul_le_mul_right _ (bound z hz))

theorem universal (n : Nat) : (program A).rate n (2 ^ limitMixed (width A (limit n))) := by
  intro k _ bank _
  exact shared A _ _ (fun z h => h) (fun z h => h.1)
    (fun z _ => Nat.pow_le_pow_right (by decide) (count_le _ (size A n _ z.1 z.2)))

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Polarity
