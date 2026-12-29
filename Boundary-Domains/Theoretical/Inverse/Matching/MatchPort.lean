import Theoretical.Inverse.Matching.MatchPerfect

/-! # The distinguished port is the only vertex of degree two -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable {M : Pairs n}

theorem matched_degree (h : Matching r M) (hn : 0 < n) (hc : n ≤ M.card)
    (p : Site n) (hp : p ≠ port n) : (withPairs M).degree p = 3 := by
  rcases (site_cases p).resolve_left hp with ⟨i,rfl⟩|⟨j,rfl⟩
  · obtain ⟨⟨a,b⟩,he,hf⟩ := mem_image.mp (covered_side hc h.first i)
    change a = i at hf
    subst a
    exact h.degree_three hn (pair_edge he) (h.fresh _ he)
  obtain ⟨⟨a,b⟩,he,hf⟩ := mem_image.mp (covered_side hc h.second j)
  change b = j at hf
  subst b
  exact h.degree_three hn (pair_edge he).symm (fun hh => h.fresh _ he hh.symm)

theorem chain_le (M : Pairs n) : chain n ≤ withPairs M :=
  le_trans (show chain n ≤ ringGraph n from le_sup_left) (ring_le _)

theorem covered_ring (hr : 3 ≤ r) :
    ∃ M : Pairs (portSize r), Matching r M ∧ portSize r ≤ M.card := by
  have hn : 2*4^(r+1) < portSize r := by unfold portSize; omega
  exact large_matching hr hn (by unfold portSize; omega)

theorem fill_degree (h : Matching r M) (hn : 0 < n) (hc : n ≤ M.card) (p : Site n) :
    (withPairs M).degree p = if p = port n then 2 else 3 := by
  split
  · subst p; exact port_degree M hn
  · exact matched_degree h hn hc p ‹_›

end BoundaryDomains.Cubic
