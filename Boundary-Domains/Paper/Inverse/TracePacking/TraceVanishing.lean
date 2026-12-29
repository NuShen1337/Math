import Paper.Inverse.TracePacking.SlowOptimal
import Paper.Inverse.TraceAlgebra.SupportFormula
import Paper.Foundations.Packing.GameTrace
import Theoretical.Inverse.MatrixDimension.MatrixRange

/-! # Vanishing edge products and the limit of the total dimension -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Tracial Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
variable {E : V → V → Prop} {w : Ultrafilter ℕ}

theorem score_limit [Fintype V] (w : Ultrafilter ℕ) (P : V → SeqMat)
    (hp : ∀ i n, IsProjection ((P i).val n)) :
    Tendsto (fun n => score (fun i => (P i).val n)) (w : Filter ℕ)
      (𝓝 (∑ i, (tau w (quotient w (P i))).re)) := by
  simpa only [score,totalRank,Nat.cast_sum,sum_div,supportMass] using total_trace w P hp

theorem vanishing_pair {P : ∀ n, Table V n} {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hp : ∀ n, Fits .complex E (u n) (P n)) {i j : V} (he : E i j) :
    Tendsto (fun n => hsSquare (P n i*P n j)) atTop (𝓝 0) := by
  have ht := hu.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun n => hs_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change hsSquare (P n i*P n j) ≤ (u n)^2
  rw [hsSquare,trace_cross ((hp n).proj i) ((hp n).proj j),
    div_le_iff₀ (by positivity : (0:ℝ) < n),mul_comm]
  exact (hp n).trace_window _ _ he

end BoundaryDomains.Free
