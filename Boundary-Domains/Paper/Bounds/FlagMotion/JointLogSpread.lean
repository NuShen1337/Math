import Theoretical.Bounds.FlagMotion.FlagIntegration

/-! # The dimension-free variance estimate for the logarithmic spectrum -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d m n : ℕ} {M N Z : Square d}
variable {V : Type} [Fintype V] {P : Table V d} {Q : ℝ → Table V d}
variable {X Y : ℝ → Square d} {t T : ℝ}

theorem spread_from_motion {x : Fin d → ℝ} {v : ℝ} (hT : 0 < T)
    (h : ∀ z : Fin d → ℝ, 2*(∑ i, z i*x i) ≤ T*(v+∑ i, (z i)^2)) :
    ∑ i, (x i)^2 ≤ T^2 * v := by
  have hm := h (fun i => x i / T)
  have h₁ : (∑ i, x i / T * x i) = (∑ i, (x i)^2) / T := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun i _ => by ring
  have h₂ : (∑ i, (x i / T)^2) = (∑ i, (x i)^2) / T^2 := by
    simp only [div_pow,Finset.sum_div]
  simp only [h₁,h₂] at hm
  field_simp at hm
  linarith

theorem log_spread (hq : IsPath P Q) (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i))
    (hr : ∀ t ≥ 0, ∀ i, (Q t i).rank = (P i).rank)
    (hy : Transport Q X Y) (hg : 0 < totalRank P) (hd : 0 < d)
    (hT : 0 < T) :
    (∑ i, (logList (metric_pos (hy.reciprocal T hT.le)) i-T*score P)^2) ≤
      (totalRank P:ℝ)*T^2*(average P Q T-score P) := by
  exact (spread_from_motion hT (joint_motion hq hp hr hy hg hd hT)).trans_eq (by ring)

end BoundaryDomains.Bounds.Flow
