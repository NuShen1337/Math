import Theoretical.Inverse.ExactClock.ComplexCompare

/-! # II.26.4. A clock at every complex order -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

open Program

theorem clock_interpolation (d : ℕ) :
    0 < L.allowance ∧ ∃ X : Input d, ∃ h : Feasible .complex X,
      ‖blockError L.p L.q (defect (X 0)) (defect (X 1)) ⟨_,rotate_unitary h⟩‖ ≤
        L.allowance * L.window d ∧
      ∀ j, ‖eval X (neutral L.p L.q j)‖ ≤ L.allowance * L.window d := by
  obtain ⟨X,hX,he⟩ := L.complex_comparison d
  have hp := zero_lt_one.trans_le L.allowance_one
  have hb := mul_nonneg hp.le (L.window_positive d).le
  refine ⟨hp,X,hX,?_,?_⟩
  · rw [comparison_value hX,he]
    apply (NonUnitalStarAlgHom.norm_apply_le _ _).trans
    rw [Prod.norm_def]
    exact max_le (by simpa only [norm_zero] using hb) (L.values_bound d)
  · rw [quad_pair] at he
    obtain ⟨h₀₀,h₀₁,h₁₀,h₁₁⟩ := quad_inj he
    dsimp only at h₀₀ h₀₁ h₁₀ h₁₁
    rintro ⟨_|_,_|_⟩
    · rwa [h₀₀,norm_zero]
    · rwa [h₀₁,norm_zero]
    · rwa [h₁₀,norm_zero]
    · rw [h₁₁]
      exact L.values_bound d

end BoundaryDomains.Clock.Curve
