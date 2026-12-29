import Theoretical.Inverse.Port.TubeIndex
import Theoretical.Inverse.Girth.EdgeAvoid

/-! # The path has no cycle and its closure has length twice the size plus one -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable {i j : Site n}

theorem crossing_chain (h : mark i + 1 = mark j) (p : (chain n).Walk i j) :
    s(i,j) ∈ p.edges := by
  by_contra hh
  have he : mark j ≤ mark i := by
    refine walk_cut (P := fun a => mark a ≤ mark i) p le_rfl ?_
    intro a b hab hm ha
    change mark a + 1 = mark b ∨ mark b + 1 = mark a at hab
    by_contra! hb
    have he : a = i := mark_injective _ (by omega)
    have he' : b = j := mark_injective _ (by omega)
    exact hh (by rwa [he,he'] at hm)
  omega

theorem chain_wide (n r : ℕ) : (r:ℕ∞) ≤ (chain n).egirth := by
  apply girth_all_returns
  intro i j he p hp
  rcases he with h|h
  · exact absurd (crossing_chain h p) hp
  · have hm := crossing_chain h p.reverse
    rw [edges_reverse,List.mem_reverse,Sym2.eq_swap] at hm
    exact absurd hm hp

theorem ring_wide (h : r ≤ 2*n+1) : (r:ℕ∞) ≤ (ringGraph n).egirth := by
  apply new_edge_girth (x:=port n) (y:=evenSite (Fin.last n)) (chain_wide n r)
  · intro a b he
    rcases he with hh|hh
    · exact Or.inl hh
    · exact Or.inr (Sym2.eq_iff.mpr ((edge_adj ..).mp hh).1)
  intro p
  have hb := (walk_change p).1
  change 2*n ≤ 2*0 + p.length at hb
  omega

end BoundaryDomains.Cubic
