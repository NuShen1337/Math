import Theoretical.Inverse.Matching.MatchEdge
import Theoretical.Inverse.Port.RingDegree

/-! # The degree contributed by the partial matching -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable {M : Pairs n} {p q t : Site n}

theorem Matching.unique (h : Matching r M)
    (ha : (withPairs M).Adj p q) (hb : (withPairs M).Adj p t)
    (hn : ¬(ringGraph n).Adj p q) (hm : ¬(ringGraph n).Adj p t) : q = t := by
  obtain ⟨e,he,he'⟩ := (match_adj.mp ha).resolve_left hn
  obtain ⟨f,hf,hf'⟩ := (match_adj.mp hb).resolve_left hm
  rcases Sym2.eq_iff.mp he' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases Sym2.eq_iff.mp hf' with ⟨h₁,rfl⟩|⟨h₁,rfl⟩
  · rw [h.first he hf (left_injective n h₁)]
  · exact absurd h₁ (distinct_sides _ _)
  · exact absurd h₁.symm (distinct_sides _ _)
  · rw [h.second he hf (right_injective n h₁)]

theorem Matching.degree_three (h : Matching r M) (hn : 0 < n)
    (ha : (withPairs M).Adj p q) (hb : ¬(ringGraph n).Adj p q) :
    (withPairs M).degree p = 3 := by
  have hh : (withPairs M).neighborFinset p = insert q ((ringGraph n).neighborFinset p) := by
    ext a
    simp only [mem_neighborFinset,mem_insert]
    constructor
    · intro he
      exact or_iff_not_imp_right.mpr fun hf => h.unique he ha hf hb
    · rintro (rfl|he)
      · exact ha
      exact ring_le M he
  rw [← card_neighborFinset_eq_degree,hh,card_insert_of_notMem (by simpa using hb),
    card_neighborFinset_eq_degree,ring_degree hn]

theorem unchanged_degree (M : Pairs n) (hn : 0 < n) (p : Site n)
    (ha : ∀ q, (withPairs M).Adj p q → (ringGraph n).Adj p q) :
    (withPairs M).degree p = 2 := by
  have he : (withPairs M).neighborFinset p = (ringGraph n).neighborFinset p := by
    ext q
    rw [mem_neighborFinset,mem_neighborFinset]
    exact ⟨ha q,fun h => ring_le M h⟩
  rw [← card_neighborFinset_eq_degree,he,card_neighborFinset_eq_degree,ring_degree hn]

theorem Matching.degree_le (h : Matching r M) (hn : 0 < n) (p : Site n) :
    (withPairs M).degree p ≤ 3 := by
  by_cases he : ∀ q, (withPairs M).Adj p q → (ringGraph n).Adj p q
  · rw [unchanged_degree M hn p he]; decide
  push Not at he
  obtain ⟨q,hh,hu⟩ := he
  exact (h.degree_three hn hh hu).le

theorem port_degree (M : Pairs n) (hn : 0 < n) : (withPairs M).degree (port n) = 2 := by
  apply unchanged_degree M hn
  intro q h
  rcases match_adj.mp h with he|⟨e,_,he⟩
  · exact he
  simp [port,evenSite,left,right,oddSite] at he
  exact absurd he.1.symm (Fin.succ_ne_zero _)

end BoundaryDomains.Cubic
