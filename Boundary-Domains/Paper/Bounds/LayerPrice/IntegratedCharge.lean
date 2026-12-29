import Theoretical.Bounds.LayerPrice.FiniteHeights
import Theoretical.Bounds.LayerPrice.PriceIntegral
import Paper.Bounds.LayerPrice.PointwiseCharge
import Paper.Bounds.MetricCuts.SpectralHeight
import Theoretical.Bounds.MetricCuts.LogSpectrum

/-! # Integrating the rank correction on a finite height interval -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}
open Flow Spectral

variable [Fintype V] {W : Frames ℂ d r}

theorem integrated_charge (hP : Fits .complex E 0 P) (hw : Ortho W)
    (he : ∀ i, W i * (W i)ᴴ = P i) (h : H.PosDef) (h₁ : 1 ≤ H) (hp : 4 ≤ p)
    (hL : 0 ≤ L) (hv : ∀ i, logList h i ≤ L)
    (hs : 0 ≤ s) (hs' : s ≤ Fintype.card V)
    (hc : ∀ m, 0 < m → m ≤ d → optimum .complex E m 0 ≤ s) :
    (∑ i, volume (compressed H (W i))) ≤
      s*(volume H + fee E W h (fun i => positive_metric_block h (hw i)) p L) +
        L*(4*Fintype.card V*d/p)+totalRank P*Real.log (1+p) := by
  have hr : ∑ i, (r i:ℝ) = totalRank P := by
    rw [totalRank,Nat.cast_sum]
    exact sum_congr rfl fun i _ => by rw [← he i,(frame_projection (hw i)).2]
  have hh := Level.integrated_price (r:=r) (p:=Real.log (1+p)) (c:=s)
    (e:=4*Fintype.card V*d/p) (logList h)
    (fun i => logList (positive_metric_block h (hw i))) (list_nonneg h h₁) hL
    (price_integrable E W h (fun i => positive_metric_block h (hw i)) p L)
    (fun w ht => by
      simp only [shifted_height _ ht.1,count_height h ht.1]
      exact pointwise_charge hw (frame_edges hP hw he) h w hp hs hs' hc)
    (fun w hw' hl => by
      have hz : height h w = 0 := by
        have ht : (height h w:ℝ) = 0 := by
          rw [← count_height h hw',Level.count_pos _ hw']
          have hy : univ.filter (fun i => w < logList h i) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun i _ => ((hv i).trans hl).not_gt
          rw [hy,card_empty,Nat.cast_zero]
        exact_mod_cast ht
      have ht := spectral_height hP hw he h (show 0 < 1/p from one_div_pos.mpr (by linarith)) w
      simp only [one_div,inv_inv,hz,Nat.cast_zero,mul_zero] at ht
      simp only [shifted_height _ hw',count_height h hw',hz,Nat.cast_zero,mul_zero]
      exact ht)
  simp only [list_volume,hr] at hh
  exact hh

end BoundaryDomains.Bounds.Budget
