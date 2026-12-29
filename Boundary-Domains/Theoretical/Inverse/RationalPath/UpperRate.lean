import Theoretical.Inverse.RationalPath.UpperSteps

/-! # Choosing a finite order with the required logarithmic cost -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

open Real

theorem ceil_control {x u : ℝ} (hx : 1 ≤ x) (hu : 0 < u) :
    ∃ N : ℕ, x ≤ (N:ℝ)*u ∧ log ((8*2^N : ℕ):ℝ) ≤
      (log 8 + (1/u+1)*log 2)*x := by
  let N := ⌈x/u⌉₊
  have h₁ : x/u ≤ N := Nat.le_ceil _
  have h₂ : (N:ℝ) ≤ (1/u+1)*x := by
    have h : (N:ℝ) < x/u+1 := Nat.ceil_lt_add_one (div_nonneg (by linarith) hu.le)
    rw [add_mul,one_mul,one_div,← div_eq_inv_mul]
    linarith
  refine ⟨N,(div_le_iff₀ hu).mp h₁,?_⟩
  push_cast
  rw [log_mul (by norm_num) (by positivity),log_pow]
  have h₈ := mul_le_mul_of_nonneg_left hx (log_nonneg (by norm_num : (1:ℝ) ≤ 8))
  have h₀ := mul_le_mul_of_nonneg_right h₂ (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith

theorem upper_rate (a : Trajectory p q) (hq : 0 < q) (hp : q < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ N : ℕ, a.error N ≤ t ∧
        log ((8*2^N : ℕ):ℝ) ≤ C*t^(-exponent p q) := by
  have hb : 0 < stepSize p := (clock_constants hq hp.le).1
  have hu := mul_pos (sub_pos.mpr (scale_bounds hq hp).1) hb
  refine ⟨log 8 + (1/(((p:ℝ)/q-1)*stepSize p)+1)*log 2,?_,?_⟩
  · have : 0 < log 8 := log_pos (by norm_num)
    have : 0 < log 2 := log_pos (by norm_num)
    positivity
  intro t ht ht'
  have hx := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht'
    (neg_nonpos.mpr (exponent_bounds hq hp).1.le)
  obtain ⟨N,he,hc⟩ := ceil_control hx hu
  exact ⟨N,error_step a hq hp ht he,hc⟩

end BoundaryDomains.Clock
