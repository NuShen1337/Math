import Theoretical.Bounds.Observation.MotionBounds

/-! # Logarithmic spread for each terminal eigenvector -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}

open Flow

theorem speed_bound {g v a T : ℝ} (hT : 0 < T)
    (h : ∀ z : ℝ, 2*z*(g-T*a) ≤ T*(v+z^2)) : |g-T*a| ≤ T*Real.sqrt v := by
  let z := (g-T*a)/T
  have hz : g-T*a = T*z := by unfold z; field_simp
  have ht := h z
  rw [hz] at ht
  have hv : z^2 ≤ v := by
    apply (mul_le_mul_iff_right₀ hT).mp
    linarith
  rw [hz,abs_mul,abs_of_pos hT]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by rwa [sq_abs])) hT.le

theorem individual_spread [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {T : ℝ}
    (hq : IsPath P Q) (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i))
    (hr : ∀ t ≥ 0, ∀ i, (Q t i).rank = (P i).rank)
    (hy : Transport Q X Y) (hg : 0 < totalRank P) (hd : 0 < d)
    (hT : 0 < T) (i : Fin d) :
    |logList (metric_pos (hy.reciprocal T hT.le)) i-T*score P| ≤
      T*Real.sqrt (totalRank P*(average P Q T-score P)) := by
  exact speed_bound hT (log_motion hq hp hr hy hg hd hT i)

end BoundaryDomains.Bounds.Budget
