import Paper.Inverse.FiniteTrace.TraceBounds
import Theoretical.Inverse.FiniteTrace.FilterRoom

/-! # Limits of distances to the diagonal sequence -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V J I : Type} {w : Ultrafilter ℕ} {d k m n : ℕ}
  {A B C : SeqMat} {x y z : ℝ}

theorem rep_distance (w : Ultrafilter ℕ) (A B : SeqMat) :
    Tendsto (fun n => hsSquare (A.val n - B.val n)) (w : Filter ℕ)
      (𝓝 (squareTwo (tau w) (quotient w A - quotient w B))) := by
  rw [← map_sub]
  exact energy_limit w (A-B)

theorem rep_complete (hw : (w : Filter ℕ) ≤ atTop) (A : ℕ → SeqMat)
    (h : ∀ i n, ‖(A i).val n‖ ≤ 2) (hc : TwoCauchy (tau w) (fun i => quotient w (A i))) :
    ∃ B : SeqMat, Tendsto (fun i => squareTwo (tau w) (quotient w (A i)-quotient w B))
      atTop (𝓝 0) := by
  obtain ⟨f,hf⟩ := row_close hw
    (fun i j n => hsSquare ((A i).val n-(A j).val n))
    (fun i j => squareTwo (tau w) (quotient w (A i) - quotient w (A j)))
    (fun i j => rep_distance w (A i) (A j)) hc
  let B : SeqMat := ⟨fun n => (A (f n)).val n,2,fun n => h (f n) n⟩
  refine ⟨B,tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩⟩
  · exact Eventually.of_forall fun i => ha.trans_le (positive_trace w _)
  · filter_upwards [hf (b/2) (half_pos hb)] with i hi
    exact (le_of_tendsto (rep_distance w (A i) B) hi).trans_lt (half_lt_self hb)

end BoundaryDomains.Tracial
