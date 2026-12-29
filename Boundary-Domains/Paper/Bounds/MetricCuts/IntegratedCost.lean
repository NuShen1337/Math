import Paper.Bounds.MetricCuts.SpectralHeight
import Paper.Bounds.Volume.MovingMetric
import Theoretical.Bounds.MetricCuts.MetricGrowth

/-! # The aggregate log-volume inequality and the finite-time average bound -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Spectral Unitary
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}

variable [Fintype V] {W : Frames ℂ d r}

theorem integrated_cost (hp : Fits .complex E 0 P) (hw : Ortho W)
    (he : ∀ i, W i * (W i)ᴴ = P i) (h : H.PosDef) (h₁ : 1 ≤ H) (hz : 0 < z) :
    (∑ i, volume (compressed H (W i))) ≤
      capped .complex E d z * volume H + totalRank P * Real.log (1+1/z) := by
  have hr : ∑ i, (r i:ℝ) = totalRank P := by
    rw [totalRank,Nat.cast_sum]
    exact sum_congr rfl fun i _ => by rw [← he i,(frame_projection (hw i)).2]
  have hh := Level.integrated (r := r) (L := Real.log (1+1/z))
    (c := capped .complex E d z) (logList h)
    (fun i => logList (positive_metric_block h (hw i))) (list_nonneg h h₁)
    (fun w hw' => by
      simp only [shifted_height _ hw',count_height h hw']
      exact spectral_height hp hw he h hz w)
  simp only [list_volume,hr] at hh
  exact hh

variable {Q : ℝ → Table V d} {T : ℝ}

theorem average_bound (hp : Fits .complex E 0 P) (hq : IsPath P Q)
    (hc : ∀ t ≥ 0, ∀ i, IsProjection (Q t i))
    (hr : ∀ t ≥ 0, ∀ i, (Q t i).rank = (P i).rank)
    (hg : 0 < totalRank P) (hz : 0 < z) (hT : 0 < T) :
    average P Q T ≤ capped .complex E d z + Real.log (1+1/z)/T := by
  choose W hw he using fun i => (hp.proj i).basis
  obtain ⟨X,Y,hy,hu⟩ := two_volumes hp.proj hq hc hr hg (W := W) hw he
  have hh := integrated_cost hp (W := W) hw he (metric_pos (hy.reciprocal T hT.le))
    (above_identity hq hc hy hT.le) hz
  rw [(hu T hT).1,(hu T hT).2] at hh
  apply (mul_le_mul_iff_right₀ (show 0 < (totalRank P:ℝ) * T by positivity)).mp
  exact hh.trans_eq (by field_simp)

end BoundaryDomains.Bounds.Flow
