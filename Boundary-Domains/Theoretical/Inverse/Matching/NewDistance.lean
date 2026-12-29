import Theoretical.Inverse.Matching.MatchInsert
import Theoretical.Inverse.Girth.ReachCard

/-! # The second edge of a matching exchange cannot close a short cycle -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable {M : Pairs n} {i j u' v' : Fin n}

theorem far_neighbor [Fintype V] (he : G.Adj a b) (hh : a ∉ near G x (r+1)) :
    b ∉ near G x r := by
  intro hm
  obtain ⟨p,hp⟩ := mem_near.mp hm
  exact hh (mem_near.mpr ⟨p.concat he.symm,by simpa using hp⟩)

theorem far_first [Fintype V] (hh : a ∉ near G x r) (h : H ≤ G)
    (p : H.Walk a x) : r ≤ p.length+1 := by
  obtain ⟨q,hq,_⟩ := mono_walk p h
  have he : ¬q.length ≤ r := fun he => hh (mem_near.mpr ⟨q.reverse,by simpa using he⟩)
  omega

theorem erase_distance (h : Matching r M) (he : (i,j) ∈ M)
    (p : (withPairs (M.erase (i,j))).Walk (right j) (left i)) :
    r ≤ p.length + 1 := by
  obtain ⟨q,hq,heq⟩ := mono_walk p (pair_mono (erase_subset (i,j) M))
  rw [← hq]
  apply return_bound h.girth (pair_edge he).symm
  rw [heq,Sym2.eq_swap]
  exact fun hm => remove_edge h he (p.edges_subset_edgeSet hm)

theorem switch_distance (h : Matching r M) (he : (i,j) ∈ M)
    (hu : right j ∉ near (withPairs M) (left u') r)
    (hv : right j ∉ near (withPairs M) (right v') r)
    (p : (withPairs (insert (i,v') (M.erase (i,j)))).Walk (left u') (right j)) :
    r ≤ p.length + 1 := by
  have hi := pair_mono (erase_subset (i,j) M)
  rcases first_cross (withPairs (M.erase (i,j))) p.reverse with
    ⟨q,hq⟩|⟨a,b,ha,hb,_,q,hq⟩
  · simpa only [hq,length_reverse] using far_first hu hi q
  have hh := Sym2.eq_iff.mp ((pair_insert _ _ a b ha).resolve_left hb)
  rw [length_reverse] at hq
  rcases hh with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact (erase_distance h he q).trans (Nat.succ_le_succ hq.le)
  exact (far_first hv hi q).trans (Nat.succ_le_succ hq.le)

end BoundaryDomains.Cubic
