import Theoretical.Quantum.GramEffects
import Theoretical.Quantum.HelstromEffect
import Theoretical.Quantum.TwistedPhaseGram
import Paper.RandomizedQuery

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace NPOracle.PhaseGram

variable {a : Nat}

private abbrev Rank := Fin (a + 1)
private abbrev Gram := Matrix (Rank (a := a)) (Rank (a := a)) ℂ

def paritySignMatrix (a : Nat) : Gram (a := a) :=
  Matrix.diagonal fun i => (sign (parityLabel i) : ℂ)

noncomputable def uniformParityScore (P Q : Gram (a := a)) : ℝ :=
  (∑ i : Rank (a := a), if parityLabel i then (Q i i).re else (P i i).re) / (a + 1 : ℝ)

private theorem previous_flips (hodd : a % 2 = 1) (i : Rank (a := a)) :
    parityLabel (previous a i) = !parityLabel i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [show previous a 0 = Fin.last a from (Equiv.symm_apply_eq _).2 (finRotate_last (n := a)).symm]
    simp [parityLabel, hodd]
  · rw [show previous a j.succ = j.castSucc from (Equiv.symm_apply_eq _).2 (finRotate_of_lt j.isLt).symm]
    have h := parity_label_flips j
    cases h₀ : parityLabel j.castSucc <;> cases h₁ : parityLabel j.succ <;> simp_all

private theorem odd_count (hodd : a % 2 = 1) :
    (∑ i : Rank (a := a), if parityLabel i then (1 : ℝ) else 0) = (a + 1 : ℝ) / 2 := by
  let f (i : Rank (a := a)) : ℝ := if parityLabel i then 1 else 0
  have h := Equiv.sum_comp (previous a) f
  have hs (i : Rank (a := a)) : f (previous a i) + f i = 1 := by
    dsimp only [f]
    rw [previous_flips hodd]
    cases parityLabel i <;> norm_num
  have hsum := congrArg (fun g : Rank (a := a) → ℝ => ∑ i, g i) (funext hs)
  change (∑ i, (f (previous a i) + f i)) = (∑ _ : Rank (a := a), (1 : ℝ)) at hsum
  simp only [Finset.sum_add_distrib, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at hsum
  change (∑ i, f i) = _
  linarith only [hsum]

theorem uniform_parity_trace {G P Q : Gram (a := a)} (hodd : a % 2 = 1)
    (hdiag : ∀ i, G i i = 1) (hSum : P + Q = G) :
    uniformParityScore P Q = 1 / 2 + (Matrix.trace (P * paritySignMatrix a)).re / (a + 1 : ℝ) := by
  classical
  have h (i : Rank (a := a)) :
      (if parityLabel i then (Q i i).re else (P i i).re) =
        (if parityLabel i then 1 else 0) + (P i i).re * sign (parityLabel i) := by
    have hsum := congrArg Complex.re (congrFun (congrFun hSum i) i)
    simp only [Matrix.add_apply, Complex.add_re, hdiag, Complex.one_re] at hsum
    cases parityLabel i <;> simp [sign]
    linarith only [hsum]
  unfold uniformParityScore
  simp only [paritySignMatrix, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  simp_rw [h]
  rw [Finset.sum_add_distrib, odd_count hodd, add_div]
  have hn : (a + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hn]

/-- The parity readout optimization for a fixed Gram is a binary-effect
trace optimization for its alternating square-root operator. -/
theorem uniform_parity_score_effect {G P Q : Gram (a := a)} (hodd : a % 2 = 1)
    (hdiag : ∀ i, G i i = 1) (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hSum : P + Q = G) :
    ∃ E : Gram (a := a), IsBinaryEffect E ∧
      uniformParityScore P Q = 1 / 2 + (Matrix.trace (E * (CFC.sqrt G * paritySignMatrix a * CFC.sqrt G))).re /
        (a + 1 : ℝ) := by
  obtain ⟨E, hE, heq⟩ := binary_effect_of_gram_split hP hQ hSum
  refine ⟨E, hE, ?_⟩
  rw [uniform_parity_trace hodd hdiag hSum, heq]
  have h : Matrix.trace ((CFC.sqrt G * E * CFC.sqrt G) * paritySignMatrix a) =
      Matrix.trace (E * (CFC.sqrt G * paritySignMatrix a * CFC.sqrt G)) := by
    calc
      _ = Matrix.trace (CFC.sqrt G * (E * CFC.sqrt G * paritySignMatrix a)) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((E * CFC.sqrt G * paritySignMatrix a) * CFC.sqrt G) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h]

theorem uniform_parity_gram_of_effect {G E : Gram (a := a)} (hodd : a % 2 = 1)
    (hdiag : ∀ i, G i i = 1) (hG : G.PosSemidef) (hE : IsBinaryEffect E) :
    ∃ P Q : Gram (a := a), P.PosSemidef ∧ Q.PosSemidef ∧ P + Q = G ∧
      uniformParityScore P Q = 1 / 2 + (Matrix.trace (E * (CFC.sqrt G * paritySignMatrix a * CFC.sqrt G))).re /
        (a + 1 : ℝ) := by
  obtain ⟨hP, hQ, hSum⟩ := gram_split_of_binary_effect hG hE
  refine ⟨_, _, hP, hQ, hSum, ?_⟩
  rw [uniform_parity_trace hodd hdiag hSum]
  have h : Matrix.trace ((CFC.sqrt G * E * CFC.sqrt G) * paritySignMatrix a) =
      Matrix.trace (E * (CFC.sqrt G * paritySignMatrix a * CFC.sqrt G)) := by
    calc
      _ = Matrix.trace (CFC.sqrt G * (E * CFC.sqrt G * paritySignMatrix a)) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((E * CFC.sqrt G * paritySignMatrix a) * CFC.sqrt G) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h]

end NPOracle.PhaseGram
