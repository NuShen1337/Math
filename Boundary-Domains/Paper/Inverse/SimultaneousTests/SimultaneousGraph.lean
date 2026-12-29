import Theoretical.Inverse.SimultaneousTests.MatrixSandwich
import Paper.Inverse.SimultaneousTests.FactorSandwich
import Paper.Inverse.ThresholdWriter.ShiftedCompiler

/-! # The same finite graph for all repeated polynomial constraints -/

noncomputable section
namespace BoundaryDomains.Simultaneous

open Finset Filter Topology
open scoped Classical ComplexOrder

open Free Program RankRing
variable {I J V : Type} {d : ℕ}

theorem simultaneous_graph [Fintype I] [Fintype J] (l r : J → I) (M : J → Expr V) :
    ∃ (W : Type) (_inst : Fintype W) (G : SimpleGraph W) (K : ℕ),
      (∀ d, 0 < d → IsGreatest (rewards (matrixTr d) l r M)
        (optimum .complex G.Adj (11*d) 0 - (K:ℝ))) ∧
      ∀ w : Ultrafilter ℕ, (w : Filter ℕ) ≤ atTop →
        IsGreatest (rewards (fun X => (Tracial.tau w X).re) l r M)
          (soft .complex G.Adj - (K:ℝ)) := by
  obtain ⟨W,inst,G,K,_,he,_,ha⟩ := Minimum.shifted_writer (coupled l r M) (Fintype.card I)
  refine ⟨W,inst,G,K,?_,?_⟩
  · intro d hd
    rw [he d hd,sub_right_comm,add_sub_cancel_left]
    exact order_value l r M hd
  · intro w hw
    rw [ha,sub_right_comm,add_sub_cancel_left]
    exact limiting_value l r M w hw

end BoundaryDomains.Simultaneous
