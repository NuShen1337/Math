import Theoretical.Inverse.MatrixDiagrams.TransferNames

/-! # A single assignment meets all tests from a given finite part -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem rank_sample [Fintype J] (L : J → Expr I) (hm : Nonempty (RankModel .complex L))
    (hx : 0 < x) :
    ∃ d, 0 < d ∧ ∃ T : Table I d, Feasible .complex T ∧
      ∀ j, ((eval T (L j)).rank:ℝ)/d < x := by
  obtain ⟨M⟩ := hm
  obtain ⟨n,hn⟩ := (M.limit.eventually_lt_const hx).exists
  refine ⟨M.order n,M.positive n,M.assign n,M.feasible n,fun j => lt_of_le_of_lt ?_ hn⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (single_le_sum
    (f:=fun i => (eval (M.assign n) (L i)).rank) (fun _ _ => Nat.zero_le _) (mem_univ j))

theorem finite_part [Nonempty I] (h : ModelsTransfer) (L : J → Expr I)
    (hm : ∀ s : Finset J, Nonempty (HSModel .complex (fun j : ↥s => L j.val)))
    (p : Finset J × ℕ) :
    ∃ d, 0 < d ∧ ∃ T : Table I d, Feasible .complex T ∧
      ∀ j ∈ p.1, ((eval T (L j)).rank:ℝ)/d < 1 / ((p.2:ℝ)+1) := by
  obtain ⟨d,hd,T,ht,he⟩ := rank_sample _ (transfer_names h _ (hm p.1))
    (show (0:ℝ) < 1 / ((p.2:ℝ)+1) by positivity)
  exact ⟨d,hd,T,ht,fun j hj => he ⟨j,hj⟩⟩

end BoundaryDomains.RankRing
