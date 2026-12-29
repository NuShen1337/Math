import Statement.Inverse.Interpolation.InterpolateData

/-! # The ramp on integer levels -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem ramp_range (k j : ℕ) : ramp k j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem ramp_zero {k j : ℕ} (h : 2*j ≤ k) : ramp k j = 0 := by
  rcases eq_zero_or_pos k with he|hp
  · simp [he,ramp]
  have hx : (2:ℝ)*j/k ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast h)
  rw [ramp,max_eq_left (sub_nonpos.mpr hx),min_eq_right zero_le_one]

theorem ramp_one {k j : ℕ} (hk : 0 < k) (h : k ≤ j) : ramp k j = 1 := by
  have hh : (2:ℝ) ≤ 2*j/k := (le_div_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num))
  rw [ramp,min_eq_left]
  exact le_max_of_le_right (by linarith)

theorem ramp_slope {k : ℕ} (hk : 0 < k) (j : ℕ) :
    0 ≤ ramp k (j+1)-ramp k j ∧ ramp k (j+1)-ramp k j ≤ 2/(k:ℝ) := by
  have hh : (2:ℝ)*(j+1)/k-1 = (2*j/k-1)+2/k := by ring
  have hp : (0:ℝ) ≤ 2/k := by positivity
  unfold ramp
  rw [Nat.cast_succ,hh]
  generalize (2:ℝ)*j/k-1 = z
  constructor
  · apply sub_nonneg.mpr
    exact min_le_min le_rfl (max_le_max le_rfl (le_add_of_nonneg_right hp))
  apply sub_le_iff_le_add'.mpr
  rcases le_total 1 (max 0 z) with he|he
  · rw [min_eq_left he]; exact (min_le_left _ _).trans (le_add_of_nonneg_right hp)
  · rw [min_eq_right he]
    refine (min_le_right _ _).trans (max_le ?_ ?_)
    · exact add_nonneg (le_max_left _ _) hp
    · exact add_le_add (le_max_right _ _) le_rfl

end BoundaryDomains.Clock.Curve
