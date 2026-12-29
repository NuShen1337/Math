import Theoretical.Foundations.MagicSquare.MagicEntries
import Theoretical.Foundations.MagicSquare.MagicConflicts
import Theoretical.Foundations.Alternation.Transfer

/-! # A packing of total rank twenty-four and the six-clique bound -/

noncomputable section
namespace BoundaryDomains.Magic

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

theorem table_fits (F : Coeff) : Fits F graph.Adj 0 table := by
  refine ⟨fun _ => joint_projection _ _,table_entries F,?_⟩
  intro u v h
  rw [edge_zero h,norm_zero]

theorem context_rank (c : Context) : ∑ a, (joint c a).rank = 4 := by
  rw [← Flips.family_rank (P := joint c) (s := univ)
    (fun a _ => joint_projection c a) (fun _ _ _ _ h => distinct_answers h),
    joint_complete]
  simp

theorem packing_rank : totalRank table = 24 := by
  rw [totalRank,Fintype.sum_prod_type]
  change ∑ c : Context, ∑ a : Answer, (joint c a).rank = 24
  simp [context_rank,Context]

theorem packing_score : score table = 6 := by
  rw [score,packing_rank]
  norm_num

theorem rank_bound {F : Coeff} {d : ℕ} {P : Table Vertex d} (h : Fits F graph.Adj 0 P) :
    totalRank P ≤ 6*d := by
  rw [← Flips.push_rank forgetAnswers h]
  simpa [Context] using totalRank_le (Flips.foldTable forgetAnswers P)

theorem order_bound (F : Coeff) (d : ℕ) : optimum F graph.Adj d 0 ≤ 6 := by
  obtain ⟨P,h,he⟩ := optimum_attained F graph.Adj d le_rfl
  rw [← he,score,← Flips.push_rank forgetAnswers h]
  simpa [score,Context] using score_le (Flips.foldTable forgetAnswers P)

theorem order_four (F : Coeff) : optimum F graph.Adj 4 0 = 6 :=
  le_antisymm (order_bound F 4) (packing_score ▸ (table_fits F).le_optimum)

theorem all_orders (F : Coeff) : strict F graph.Adj = 6 := by
  refine le_antisymm (envelope_le le_rfl ?_) ?_
  · exact fun d _ _ hp => hp.le_optimum.trans (order_bound F d)
  · rw [← packing_score]
    exact (table_fits F).le_envelope (by decide)

end BoundaryDomains.Magic
