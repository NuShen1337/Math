import Theoretical.Bounds.RowMoments.PrefixMoment
import Theoretical.Bounds.RowMoments.RangeWeights
import Theoretical.Bounds.RowMoments.RowSquare

/-! # A quadratic fluctuation bound with the variance loss kept separate -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
variable {r : A → Fin m} {c : A → ℝ} {f g : Word A → ℝ}

theorem fluctuation_bound (hw : ∀ z, 0 < w z) (hn : normalized r c) :
    moment w (fun x => (fluctuation r c w x)^2) ≤ 160*m*mass w := by
  unfold fluctuation
  rw [squared_sum hw _ (predictable_slope r c w)]
  calc
    _ ≤ ∑ a, (c a)^2*(160*mass w) := by
      refine sum_le_sum fun a _ => (moment_le hw (slope_sq hw hn a)).trans ?_
      rw [moment_scale,moment_add,moment_const]
      have h : moment w (fun x => (prior r c w a x)^2) + 1*mass w ≤ 5*mass w := by
        unfold prior
        linarith only [partial_second hw hn (past a) (r a)]
      refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 32*(c a)^2)).trans ?_
      exact le_of_eq (by ring)
    _ = _ := by rw [← Finset.sum_mul,row_mass hn]; ring

theorem squared_error (hw : ∀ z, 0 < w z) (hn : normalized r c)
    (hc : ∀ a, (c a)^2 ≤ t) (ht : 0 ≤ t) :
    moment w (fun x => ((∑ i, (running r c w univ x i)^2)-m)^2) ≤
      m*(320*mass w+32*t*excess w (fun _ => 1)) := by
  have hs (x : Word A) : ((∑ i, (running r c w univ x i)^2)-m)^2 ≤
      2*(fluctuation r c w x)^2 + 2*(penalty c w x)^2 := by
    rw [energy_decomposition hn]
    nlinarith only [sq_nonneg (fluctuation r c w x + penalty c w x)]
  refine (moment_le hw hs).trans ?_
  rw [moment_add,moment_scale,moment_scale]
  linarith only [fluctuation_bound hw hn,penalty_sq hw hn hc ht]

end BoundaryDomains.Bounds.Local
