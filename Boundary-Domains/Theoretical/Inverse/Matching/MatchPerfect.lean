import Theoretical.Inverse.Matching.MatchDegree
import Theoretical.Inverse.Matching.MatchSwitch

/-! # A complete matching in a sufficiently large ring -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable {M : Pairs n}

theorem missing_side (h : M.card < n) (f : Fin n × Fin n → Fin n) :
    ∃ i, i ∉ M.image f := by
  by_contra! he
  have hi : univ ⊆ M.image f := fun i _ => he i
  exact h.not_ge (by simpa using (card_le_card hi).trans card_image_le)

theorem Matching.grow (h : Matching r M) (hr : 3 ≤ r) (hn : 2*4^(r+1) < n)
    (hc : M.card < n) : ∃ N : Pairs n, Matching r N ∧ M.card < N.card := by
  obtain ⟨u,hu⟩ := missing_side hc Prod.fst
  obtain ⟨v,hv⟩ := missing_side hc Prod.snd
  obtain ⟨i,hx,hy⟩ := far_point (h.degree_le (by omega)) (left u) (right v)
    (left_injective n) hn
  by_cases hi : i ∈ M.image Prod.fst
  · obtain ⟨⟨a,b⟩,he,ha⟩ := mem_image.mp hi
    change a = i at ha
    subst a
    exact h.exchange hr he hu hv hx hy
  exact h.larger hr hi hv hy

theorem large_matching (hr : 3 ≤ r) (hn : 2*4^(r+1) < n) (hk : r ≤ 2*n+1) :
    ∃ M : Pairs n, Matching r M ∧ n ≤ M.card := by
  let S := univ.filter (Matching (n:=n) r)
  have hs : S.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,empty_matching hk⟩⟩
  obtain ⟨M,hm,he⟩ := exists_max_image S Finset.card hs
  have hh := (mem_filter.mp hm).2
  refine ⟨M,hh,?_⟩
  by_contra! hc
  obtain ⟨N,hN,hn'⟩ := hh.grow hr hn hc
  exact hn'.not_ge (he N (mem_filter.mpr ⟨mem_univ _,hN⟩))

theorem covered_side (h : n ≤ M.card) {f : Fin n × Fin n → Fin n}
    (hf : Set.InjOn f (↑M : Set (Fin n × Fin n))) (i : Fin n) :
    i ∈ M.image f := by
  have he : M.image f = univ := eq_univ_of_card _ (by
    rw [card_image_iff.mpr hf,Fintype.card_fin]
    exact le_antisymm (by
      have ha := card_le_univ (M.image f)
      rwa [card_image_iff.mpr hf,Fintype.card_fin] at ha) h)
  rw [he]
  exact mem_univ _

end BoundaryDomains.Cubic
