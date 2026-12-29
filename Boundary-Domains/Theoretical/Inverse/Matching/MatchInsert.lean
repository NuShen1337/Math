import Theoretical.Inverse.Matching.MatchEdge
import Theoretical.Inverse.Port.TubeGirth
import Theoretical.Inverse.Girth.EscapeWalk

/-! # Girth-preserving addition and deletion of a matching edge -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable {M : Pairs n} {e : Fin n × Fin n} {i j : Fin n}

theorem empty_matching (hr : r ≤ 2*n+1) : Matching r (∅ : Pairs n) := by
  have he : withPairs (∅ : Pairs n) = ringGraph n := by
    ext a b
    simp [match_adj]
  exact ⟨by simp,by simp,by simp,by rw [he]; exact ring_wide hr⟩

theorem Matching.erase (h : Matching r M) (e) : Matching r (M.erase e) := by
  have he := erase_subset e M
  exact ⟨h.first.mono he,h.second.mono he,fun f hf => h.fresh f (he hf),
    h.girth.trans (egirth_anti (pair_mono he))⟩

theorem remove_edge (h : Matching r M) (he : e ∈ M) :
    ¬(withPairs (M.erase e)).Adj (left e.1) (right e.2) := by
  rw [match_adj,not_or]
  refine ⟨h.fresh e he,?_⟩
  rintro ⟨f,hf,hq⟩
  exact (mem_erase.mp hf).1 (pair_eq.mp hq).symm

theorem insert_injective {f : Fin n × Fin n → Fin n}
    (h : Set.InjOn f (↑M : Set (Fin n × Fin n)))
    (he : f e ∉ M.image f) :
    Set.InjOn f (↑(insert e M) : Set (Fin n × Fin n)) := by
  intro a h₁ b h₂ hab
  rcases mem_insert.mp h₁ with rfl|ha <;> rcases mem_insert.mp h₂ with rfl|hb
  · rfl
  · exact absurd (mem_image.mpr ⟨b,hb,hab.symm⟩) he
  · exact absurd (mem_image.mpr ⟨a,ha,hab⟩) he
  · exact h ha hb hab

theorem Matching.insert (h : Matching r M) (hr : 3 ≤ r)
    (hi : i ∉ M.image Prod.fst) (hj : j ∉ M.image Prod.snd)
    (hw : ∀ p : (withPairs M).Walk (left i) (right j), r ≤ p.length+1) :
    Matching r (insert (i,j) M) := by
  refine ⟨insert_injective h.first hi,insert_injective h.second hj,?_,
    new_edge_girth h.girth (pair_insert M (i,j)) hw⟩
  intro e he
  rcases mem_insert.mp he with rfl|he
  · intro ha
    have hh := hw (.cons (ring_le M ha) .nil)
    simp only [length_cons,length_nil] at hh
    omega
  exact h.fresh _ he

end BoundaryDomains.Cubic
