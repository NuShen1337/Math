import Paper.Foundations.GroupGraphs.MainGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Order and connectedness of the graph with an independent side -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

open Compiler

theorem quota_lower (p : Test a b 718 → Row (Register b 718)) :
    3 ≤ globalQuota p := by
  let f : Fin 3 → Test a b 718 := fun k => .inr (.inr (.inl k))
  have hi : Function.Injective f := by
    intro i j h
    exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
  rw [globalQuota]
  refine le_trans ?_ (Nat.le_add_left _ _)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hi

theorem connected_join {W : Type} (G : SimpleGraph W) [Nonempty W]
    {k : ℕ} (hk : 0 < k) :
    (graphJoin G (⊥ : SimpleGraph (Fin k))).Connected := by
  let i : Fin k := ⟨0,hk⟩
  let w : W := Classical.arbitrary W
  let H : SimpleGraph (Fin k) := ⊥
  have he (x : W) (j : Fin k) : (graphJoin G H).Reachable (.inl x) (.inr j) :=
    (join_cross x j).reachable
  refine SimpleGraph.Connected.mk ?_
  rintro (x|u) (y|v)
  · exact (he x i).trans (he y i).symm
  · exact he x v
  · exact (he y u).symm
  · exact (he w u).symm.trans (he w v)

theorem size_of_join {W : Type} [Fintype W] {B : ℕ} (h : Fintype.card W = 11*B)
    (hb : 3 ≤ B) :
    Fintype.card (W ⊕ Fin (B-1)) = 12*B-1 := by
  rw [Fintype.card_sum,Fintype.card_fin,h]
  omega

end BoundaryDomains.RootTable
