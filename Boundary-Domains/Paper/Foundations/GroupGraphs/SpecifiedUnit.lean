import Paper.Foundations.GroupGraphs.JoinGraph
import Paper.Foundations.GroupGraphs.RationalOrders

/-! # The strict and positive-window values for any realization of the weighted rows -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short Compiler
open scoped Matrix Matrix.Norms.L2Operator Classical

theorem unit_graph_on (p : Test unitCopies 2 718 → Row (Register 2 718))
    (hp : ∀ j, ∀ {m : ℕ} (X : BoundaryDomains.Table (Register 2 718) m),
      (p j).value X = eval X (mainTests unitCopies 2 j)) :
    let H := undirected _ (global_irrefl p)
    let B := globalQuota p
    let G := graphJoin H (⊥ : SimpleGraph (Fin (B-1)))
    Fintype.card (GlobalGraph p) = 11*B ∧ 3 ≤ B ∧
    (∀ d, 0 < d → optimum .complex H.Adj (11*d) 0 = (B:ℝ)-1) ∧
    (∀ d, 0 < d → optimum .complex H.Adj d 0 ≤ (B:ℝ)-1) ∧
    (∀ F t, 0 < t → t ≤ 1/2^27 → IsGreatest (spectrum F H.Adj t) (B:ℝ)) ∧
    G.Connected ∧ Fintype.card (GlobalGraph p ⊕ Fin (B-1)) = 12*B-1 ∧
    ∀ F, (∀ d, 0 < d → optimum F G.Adj d 0 = (B:ℝ)-1) ∧
      (∀ t, 0 < t → t ≤ 1/2^28 → IsGreatest (spectrum F G.Adj t) (B:ℝ)) ∧
      strict F G.Adj = (B:ℝ)-1 ∧ soft F G.Adj = (B:ℝ) := by
  let H := undirected _ (global_irrefl p)
  have hw := main_windows unitCopies 2 p hp H (fun F d z => undirected_optimum F _ _ d z)
  have hs := (short_equations_on p unitProgram hp).1
  have he (d : ℕ) (hd : 0 < d) : optimum .complex H.Adj (11*d) 0 = (globalQuota p:ℝ)-1 := by
    rw [← (hs d hd).trans (unit_price hd),sub_sub_cancel]
  have hu (d : ℕ) (hd : 0 < d) : optimum .complex H.Adj d 0 ≤ (globalQuota p:ℝ)-1 :=
    cap_here (fun m hm => (he m hm).le) hd
  have hb := quota_lower p
  have hc := global_size p
  have : Nonempty (GlobalGraph p) := Fintype.card_pos_iff.mp
    (by rw [hc];exact Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) hb))
  exact ⟨hc,hb,he,hu,hw,connected_join H (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide) hb)),
    size_of_join hc hb,complete_unit_join hb hu (hw .complex)⟩

end BoundaryDomains.RootTable
