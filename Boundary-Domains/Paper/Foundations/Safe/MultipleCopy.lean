import Paper.Foundations.EffectiveCuts.RealClip

/-! # Amplification by disjoint copies inside the testing class -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem UnitGraph.amplified (U : UnitGraph) (T : Graph) (s : ℕ) :
    (U.raise (T.copies s) 0).a = U.mass (T.copies s) 0 + (s:ℝ)*T.a := by
  obtain ⟨_,_,ha,hv⟩ := U.formula (T.copies s) 0
  rw [Graph.gap,ha,Graph.copies_soft,Nat.cast_zero,sub_zero,
    max_eq_right (mul_nonneg (Nat.cast_nonneg _) T.nonneg)] at hv
  linarith

theorem division_error {u v w : ℝ} {k : ℕ} (hv : v = w + (2:ℝ)^k*u)
    {t : ℝ} (h : |t-v| ≤ 1) : |(t-w)/(2:ℝ)^k-u| ≤ (1/2:ℝ)^k := by
  have h0 : 0 < (2:ℝ)^k := by positivity
  have e : (t-w)/(2:ℝ)^k-u = (t-v)/(2:ℝ)^k := by
    rw [hv]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos h0,div_pow,one_pow]
  exact div_le_div_of_nonneg_right h h0.le

end BoundaryDomains.Effective
