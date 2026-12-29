import Paper.Bounds.Profiles.Padding
import Paper.Inverse.Assembly.Period

/-! # Integral losses, stabilization on every residue class and saturation of the cap -/

noncomputable section
namespace BoundaryDomains.Bounds.WindowPadding

variable {V : Type*} {E : V → V → Prop} {z : ℝ} {d m b c B D k r : ℕ}
  {P : Table V m} {Q : Table V r}

variable [Fintype V] {F : Coeff} {q : ℕ}

theorem deficit_formula (hz : 0 ≤ z) (hp : optimum F E d z ≤ q) :
    (deficit F E z q d:ℝ) = d*((q:ℝ) - optimum F E d z) := by
  have he := optimum_mul_order F E d hz
  have ht : peakRank F E z d ≤ q*d := by
    have h := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg d)
    rw [he,mul_comm (d:ℝ)] at h
    exact_mod_cast h
  rw [deficit,Nat.cast_sub ht,Nat.cast_mul,mul_sub,he,mul_comm]

theorem residue_values (hz : 0 ≤ z) (hm : 0 < m) (hf : deficit F E z q m = 0)
    (r : ℕ) :
    Antitone (fun j => deficit F E z q (j*m+r)) ∧
    ∃ J c : ℕ, ∀ j ≥ J, deficit F E z q (j*m+r) = c := by
  let f := deficit F E z q
  have step (d : ℕ) : f (d+m) ≤ f d := by
    simpa [f,hf] using deficit_subadditive F E hz q d m
  constructor
  · apply antitone_nat_of_succ_le
    intro j
    rw [Nat.succ_mul,add_right_comm]
    exact step _
  obtain ⟨N,hN⟩ := period_of_descent hm step
  refine ⟨N,f (N*m+r),fun j hj => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_mul,add_right_comm]
  exact TailPeriod.iterate hN (le_trans (Nat.le_mul_of_pos_right N hm)
    (Nat.le_add_right _ _)) k

theorem full_cap (hz : 0 ≤ z) (hm : 0 < m) (hf : deficit F E z q m = 0)
    (hu : ∀ d, 0 < d → optimum F E d z ≤ q) (hD : m ≤ D) :
    capped F E D z = q := by
  have h := (deficit_zero_iff hz hm).mp hf
  exact (capped_le (hm.trans_le hD) (fun d hd _ => hu d hd)).antisymm
    (((reaches_iff hm hz).mp h).trans (optimum_le_capped F E hz hm hD))

end BoundaryDomains.Bounds.WindowPadding
