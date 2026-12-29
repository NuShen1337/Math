import Statement.Inverse.JointCosts.ProfileData

/-! # A lower bound for dense output at any successful order -/

noncomputable section
namespace BoundaryDomains.Joint

open Real

theorem dense_entries {V : Type} [Fintype V] {F : Coeff} {E : V → V → Prop}
    {z a r : ℝ} {d m : ℕ} (h : Minimum F E z a d)
    (hl : r ≤ log d) (hm : Reaches F E z a m) :
    Fintype.card (Fin m × Fin m) = m^2 ∧
    exp (2*r) ≤ Fintype.card (Fin m × Fin m) := by
  have he : Fintype.card (Fin m × Fin m) = m^2 := by simp [pow_two]
  refine ⟨he,?_⟩
  have hd : 0 < (d:ℝ) := by exact_mod_cast h.hit.1
  have hdm : (d:ℝ) ≤ m := by exact_mod_cast h.lower _ hm
  have hlog : r ≤ log m := hl.trans (Real.log_le_log hd hdm)
  rw [he,Nat.cast_pow,two_mul,exp_add]
  have h₁ : exp r ≤ (m:ℝ) := (Real.exp_le_exp.mpr hlog).trans_eq
    (Real.exp_log (by exact_mod_cast hm.1))
  rw [pow_two]
  exact mul_self_le_mul_self (exp_pos _).le h₁

end BoundaryDomains.Joint
