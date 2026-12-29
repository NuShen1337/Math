import Theoretical.Inverse.CostSwitching.CostJoinBound
import Paper.Foundations.Packing.JoinBounds

/-! # An independent branch fixes every strict optimum over one coefficient field -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock Factor
open scoped Classical

variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k M : ℕ}

theorem independent_branch (hm : 0 < M) (hg : strict F G.Adj ≤ M) (hd : 0 < d) :
    optimum F (graphJoin G (Clip.isolated M)).Adj d 0 = M := by
  obtain ⟨T,hT,he⟩ := optimum_attained F (graphJoin G (Clip.isolated M)).Adj d (le_refl 0)
  refine le_antisymm (he.ge.trans (field_join_score hm hg hT hd)) ?_
  let R : Table (Fin M) d := fun _ => 1
  have hr : Fits F (Clip.isolated M).Adj 0 R :=
    ⟨fun _ => projection_one _,fun _ => admits_one_matrix F,fun _ _ h => False.elim h⟩
  have hv := (join_zero_left G hr le_rfl).le_optimum
  rw [padded_right] at hv
  have hd' : (d:ℝ) ≠ 0 := by positivity
  simpa [score,totalRank,R,Matrix.rank_one,hd'] using hv

theorem CostLayer.cap_room (h : CostLayer L G q 4 u) (hu : 2 ≤ u) :
    4 < q := by
  have hh : 0 ≤ strict .rational G.Adj := by
    have hs := (fits_zero .rational G.Adj 1 (le_refl 0)).le_envelope one_pos
    simpa [strict,score,totalRank] using hs
  exact_mod_cast (show (4:ℝ) < q by linarith [h.rat])

end BoundaryDomains.Joint
