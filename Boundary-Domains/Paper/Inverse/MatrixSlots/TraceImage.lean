import Paper.Inverse.MatrixSlots.ReservedTrace
import Theoretical.Inverse.MatrixSlots.AddFrame

/-! # Replacing a representative without changing its class -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

open Tracial

theorem representative_limit (w : Ultrafilter ℕ) {A : SeqMat} (ha : ∀ n, IsProjection (A.val n)) :
    Tendsto (fun n => ((A.val n).rank:ℝ)/n) (w : Filter ℕ)
      (𝓝 (tau w (quotient w A)).re) := by
  apply ((Complex.continuous_re.tendsto _).comp (tau_limit w A)).congr
  intro n
  change (mean (A.val n)).re = _
  rw [mean_projection (ha n),Complex.ofReal_re]

theorem same_class {w : Ultrafilter ℕ} {A B : SeqMat}
    (ha : ∀ n, IsProjection (A.val n)) (hb : ∀ n, IsProjection (B.val n))
    (he : ∀ n, B.val n * A.val n = A.val n)
    (ht : Tendsto (fun n => ((B.val n).rank:ℝ)/n) (w : Filter ℕ)
      (𝓝 (tau w (quotient w A)).re)) : quotient w B = quotient w A := by
  apply (quotient_eq B A).mpr
  have hl := ht.sub (representative_limit w ha)
  rw [sub_self] at hl
  apply hl.congr
  intro n
  exact (enlargement_cost (ha n) (hb n) (he n)).symm

end BoundaryDomains.RankRing
