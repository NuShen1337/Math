import Statement.Inverse.Programs.RankModelData
import Theoretical.Inverse.Programs.HSModel

/-! # Vanishing strict cost and normalized rank models -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type*} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

variable [Fintype J] {L : J → Expr V}

theorem rank_numerator (L : J → Expr V) (X : Table V d) :
    rankCost L X = (numerator L 0 X : ℝ)/d := by
  simp only [rankCost,numerator,badCount_at_zero]

theorem RankModel.zero_cost (M : RankModel F L) : best F L 0 = 0 := by
  refine le_antisymm ?_ (best_nonneg _ _ _)
  refine ge_of_tendsto M.limit (Eventually.of_forall fun n => ?_)
  rw [rank_numerator]
  exact (best_le _ _ _ (M.positive n)).trans (price_le _ _ (M.feasible n))

theorem rank_assignment (h : best F L 0 = 0) (ht : 0 < t) :
    ∃ d, 0 < d ∧ ∃ X : Table V d, Feasible F X ∧ rankCost L X < t := by
  obtain ⟨_,⟨d,hd,rfl⟩,he⟩ := exists_lt_of_csInf_lt
    (show {x | ∃ d, 0 < d ∧ price F L d 0 = x}.Nonempty from ⟨_,1,one_pos,rfl⟩)
    (show best F L 0 < t from h.trans_lt ht)
  obtain ⟨X,hx,hX⟩ := price_attained F L d 0
  exact ⟨d,hd,X,hx,by rw [rank_numerator]; exact hX.trans_lt he⟩

theorem strict_iff_rank (F : Coeff) (L : J → Expr V) :
    best F L 0 = 0 ↔ Nonempty (RankModel F L) := by
  refine ⟨fun h => ?_,fun ⟨M⟩ => M.zero_cost⟩
  obtain ⟨u,_,hp,hu⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose d hd X hx he using fun n => rank_assignment h (hp n)
  refine ⟨⟨d,hd,X,hx,?_⟩⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => ?_) (fun n => (he n).le)
  rw [rank_numerator]
  positivity

end BoundaryDomains.Program
