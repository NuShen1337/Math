import Theoretical.Bounds.EndpointTest.TraceBound

/-! # Strictly positive threshold within any requested error -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem small_cut (b k n : ℕ) (hz : 0 < x) :
    ∃ η : ℝ, 0 < η ∧ (k : ℝ)*Real.sqrt η < 1/2 ∧
      4*(n : ℝ)*b^2*k*Real.sqrt η ≤ x := by
  have hu (r : ℝ) : Tendsto (fun w : ℝ => r*w) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun w : ℝ => r*w) (𝓝[>] 0) (𝓝 (r*0)) :=
      (show Continuous (fun w : ℝ => r*w) by fun_prop).continuousWithinAt.tendsto
    rwa [mul_zero] at hu
  have h₁ := (hu k).eventually_lt_const (show (0:ℝ)<1/2 by norm_num)
  have h₂ := (hu (4*(n : ℝ)*b^2*k)).eventually_lt_const hz
  have h₀ : ∀ᶠ w : ℝ in 𝓝[>] 0, 0 < w := self_mem_nhdsWithin
  obtain ⟨w,hw,ha,hb⟩ := (h₀.and (h₁.and h₂)).exists
  change 0 < w at hw
  exact ⟨w^2,by positivity,by rwa [Real.sqrt_sq hw.le],by rw [Real.sqrt_sq hw.le]; exact hb.le⟩

end BoundaryDomains.Bounds.Capacity
