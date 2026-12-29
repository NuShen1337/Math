import Theoretical.Inverse.Matching.MatchPort
import Theoretical.Foundations.Packing.CyclePath
import Theoretical.Foundations.Tables.Edge

import Statement.Foundations.Experiments.CycleData

/-! # The one-port graph has an exact integer score cap -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {M : Pairs n} {F : Coeff} {z : ℝ}

theorem odd_nonadjacent (M : Pairs n) (i j : Fin n) :
    ¬(withPairs M).Adj (oddSite i) (oddSite j) := by
  rw [match_adj,not_or]
  refine ⟨?_,?_⟩
  · rw [ringGraph,sup_adj,edge_adj]
    simp only [chain,oddSite,mark,port,evenSite]
    simp
    omega
  rintro ⟨e,_,he⟩
  simp [oddSite,left,evenSite] at he

theorem port_assignment (M : Pairs n) (F : Coeff) (d : ℕ) (hz : 0 ≤ z) :
    Fits F (withPairs M).Adj z (Cycle.independent n d) ∧
      Cycle.independent n d (port n) = 0 ∧ totalRank (Cycle.independent n d) = n*d := by
  refine ⟨⟨?_,?_,?_⟩,rfl,?_⟩
  · rintro (i|j)
    · exact projection_zero d
    · exact projection_one d
  · rintro (i|j) a b
    · exact F.zero
    · exact admits_one_matrix F a b
  · rintro (i|j) (a|b) h
    · simpa [Cycle.independent] using hz
    · simpa [Cycle.independent] using hz
    · simpa [Cycle.independent] using hz
    · exact absurd h (odd_nonadjacent M j b)
  · simp [totalRank,Fintype.sum_sum_type,Cycle.independent]

theorem port_cap (hn : 0 < n) {P : Table (Site n) d}
    (h : Fits F (withPairs M).Adj z P) (hz : z < Cycle.jump n) :
    totalRank P ≤ n*d := by
  have ht : (ringGraph n).Adj (port n) (evenSite (Fin.last n)) := by
    rw [ring_edge hn]
    simp [port,evenSite,mark]
  rw [totalRank,Fintype.sum_sum_type]
  apply Cycle.below_jump (fun i => P (.inl i)) (fun j => P (.inr j))
    (fun _ => h.proj _) (fun _ => h.proj _) _ (h.edge _ _ (ring_le M ht)) hz
  intro j
  exact ⟨h.edge _ _ (chain_le M (odd_edges j).1),h.edge _ _ (chain_le M (odd_edges j).2)⟩

end BoundaryDomains.Cubic
