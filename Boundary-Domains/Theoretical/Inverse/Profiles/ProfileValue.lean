import Theoretical.Inverse.Profiles.ArcBounds

/-! # The inverse profile and its two-sided scale -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem arc_interval (hs : s ∈ Set.Icc (0:ℝ) 1) : L.arc s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨L.arc_zero.ge.trans (L.arc_strict.monotoneOn (Set.left_mem_Icc.mpr zero_le_one) hs hs.1),
    (L.arc_strict.monotoneOn hs (Set.right_mem_Icc.mpr zero_le_one) hs.2).trans_eq L.arc_one⟩

theorem inverse_arc (hs : s ∈ Set.Icc (0:ℝ) 1) : L.site (L.arc s) = s := by
  obtain ⟨hx,he⟩ := L.site_spec (L.arc_interval hs)
  exact L.arc_strict.injOn hx hs he

theorem site_zero : L.site 0 = 0 :=
  by simpa only [L.arc_zero] using L.inverse_arc (Set.left_mem_Icc.mpr zero_le_one)

theorem site_one : L.site 1 = 1 :=
  by simpa only [L.arc_one] using L.inverse_arc (Set.right_mem_Icc.mpr zero_le_one)

theorem site_positive (hy : y ∈ Set.Ioc (0:ℝ) 1) : 0 < L.site y := by
  obtain ⟨hs,he⟩ := L.site_spec (Set.Ioc_subset_Icc_self hy)
  exact hs.1.lt_of_ne fun hn => hy.1.ne (L.arc_zero.symm.trans ((congrArg L.arc hn).trans he))

theorem arc_bounds (hs : s ∈ Set.Icc (0:ℝ) 1) :
    L.a*s^L.δ ≤ L.arc s ∧ L.arc s ≤ s^L.δ := by
  have h := Real.rpow_le_rpow_of_exponent_ge' hs.1 hs.2 L.delta_pos.le (by linarith [L.delta_lt] : L.δ ≤ 2)
  rw [Real.rpow_two] at h
  rw [arc,a]
  exact ⟨le_add_of_nonneg_right (mul_nonneg L.b_pos.le (sq_nonneg _)),by
    linarith [mul_le_mul_of_nonneg_left h L.b_pos.le]⟩

theorem site_bounds (hy : y ∈ Set.Icc (0:ℝ) 1) :
    y^L.γ ≤ L.site y ∧ L.site y ≤ (y/L.a)^L.γ := by
  obtain ⟨hs,he⟩ := L.site_spec hy
  obtain ⟨hl,hu⟩ := L.arc_bounds hs
  rw [he] at hl hu
  have h := Real.rpow_le_rpow hy.1 hu L.gamma_pos.le
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg hs.1 L.δ)
    ((le_div_iff₀' L.a_pos).mpr hl) L.gamma_pos.le
  rw [← Real.rpow_mul hs.1,mul_comm L.δ,L.gamma_delta,Real.rpow_one] at h h'
  exact ⟨h,h'⟩

end BoundaryDomains.Clock.Curve
