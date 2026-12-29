import Theoretical.Inverse.MixedMoments.SignCorner
import Theoretical.Inverse.RankIdeal.RankRepetition

/-! # Choosing a sign corner of normalized rank at least one half -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Matrix RankRing Filter

variable {D : Tower} {J : D.Space}

theorem block_subadd {I K : Type} [Fintype I] [Fintype K] (P Q : Matrix I K D.Space) :
    D.rk (P+Q) ≤ D.rk P + D.rk Q := by
  obtain ⟨A,rfl⟩ := lift_matrix D P
  obtain ⟨B,rfl⟩ := lift_matrix D Q
  have he : (A+B).map D.reduce = A.map D.reduce + B.map D.reduce := by
    ext i j
    simp
  rw [← he]
  apply le_of_tendsto_of_tendsto (rk_limit (A+B)) ((rk_limit A).add (rk_limit B))
  refine Eventually.of_forall fun i => ?_
  simp only [count,← add_div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (rows_add (flat (panel A i))
    (flat (panel B i))) |>.trans (Nat.cast_add _ _).le) (by positivity)

theorem sign_corner (hj : J ∈ unitary D.Space) (hs : J*J = -1) :
    ∃ P : D.Space, star P = P ∧ P*P = P ∧
      (1:ℝ)/2 ≤ D.rk (Matrix.of fun _ _ : Unit => P) ∧
      (J*P = Complex.I • P ∨ J*P = (-Complex.I) • P) ∧
      ∀ X : D.Space, Commute J X → Commute P X := by
  let P := (2:ℂ)⁻¹ • (1 + (-Complex.I) • J)
  let Q := (2:ℂ)⁻¹ • (1 + (-Complex.I) • (-J))
  have he : P+Q = 1 := by
    unfold P Q
    rw [← smul_add,smul_neg,add_add_add_comm,add_neg_cancel,add_zero,← two_smul ℂ,
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  let p := Matrix.of fun _ _ : Unit => P
  let q := Matrix.of fun _ _ : Unit => Q
  have h₁ : p+q = 1 := by
    ext ⟨⟩ ⟨⟩
    simpa [p,q] using he
  have h₂ : (1:ℝ) ≤ D.rk p + D.rk q := by
    have hu := block_subadd p q
    rwa [h₁,rk_one,Fintype.card_unit,Nat.cast_one] at hu
  by_cases h : (1:ℝ)/2 ≤ D.rk p
  · obtain ⟨ha,hb,hc,hd⟩ := sign_projection hj hs
    exact ⟨P,ha,hb,h,.inl hc,hd⟩
  · have hj' : -J ∈ unitary D.Space :=
      ⟨by rw [star_neg,neg_mul_neg,hj.1],by rw [star_neg,neg_mul_neg,hj.2]⟩
    obtain ⟨ha,hb,hc,hd⟩ := sign_projection hj' (by rw [neg_mul_neg,hs])
    refine ⟨Q,ha,hb,show (1:ℝ)/2 ≤ D.rk q by linarith,.inr ?_,fun X hX => hd X hX.neg_left⟩
    change -J*Q = Complex.I • Q at hc
    rw [neg_mul] at hc
    rw [neg_smul,← hc,neg_neg]

end BoundaryDomains.Moment
