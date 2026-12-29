import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Enumerating a finite connected graph with connected prefixes -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open scoped Classical

open SimpleGraph Finset

variable {α : Type} {T : SimpleGraph α}

theorem exit_walk {S : Finset α} {a b : α} (w : T.Walk a b)
    (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, T.Adj u v := by
  induction w with
  | nil => exact False.elim (hb ha)
  | @cons x y z h _ ih =>
    by_cases hy : y ∈ S
    · exact ih hy hb
    · exact ⟨x,ha,y,hy,h⟩

theorem extend_visits [Fintype α] (h : T.Connected) {n : ℕ} (hn : n ≤ Fintype.card α) :
    ∃ f : ℕ → α, (∀ j < n, ∀ k < j, f k ≠ f j) ∧
      (∀ j < n, 0 < j → ∃ p < j, T.Adj (f p) (f j)) := by
  obtain ⟨a⟩ := h.nonempty
  induction n with
  | zero => exact ⟨fun _ => a,by simp,by simp⟩
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      exact ⟨fun _ => a,fun j hj k hk => by omega,fun j hj hj' => by omega⟩
    obtain ⟨f,hr,hp⟩ := ih (by omega)
    let S := (range n).image f
    have hs : S.card < (univ : Finset α).card := by
      rw [card_univ]
      exact (card_image_le.trans_eq (card_range n)).trans_lt hn
    obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card hs
    obtain ⟨w⟩ := h (f 0) b
    have hf : ∀ i < n, f i ∈ S := fun i hi => mem_image_of_mem _ (mem_range.mpr hi)
    obtain ⟨u,hu,v,hv,hadj⟩ := exit_walk w (hf 0 (Nat.pos_of_ne_zero h0)) hb
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hu
    have hpn := mem_range.mp hp'
    refine ⟨Function.update f n v,?_,?_⟩
    · intro j hj k hk
      rw [Function.update_of_ne (show k ≠ n by omega)]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · rw [Function.update_of_ne hlt.ne]
        exact hr j hlt k hk
      · rw [Function.update_self]
        exact fun he => hv (he ▸ hf k hk)
    · intro j hj hj'
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · obtain ⟨q,hq,he⟩ := hp j hlt hj'
        refine ⟨q,hq,?_⟩
        rw [Function.update_of_ne hlt.ne,Function.update_of_ne (hq.trans hlt).ne]
        exact he
      · refine ⟨p,hpn,?_⟩
        rw [Function.update_self,Function.update_of_ne hpn.ne]
        exact hadj

theorem connected_order [Fintype α] (h : T.Connected) :
    ∃ f : ℕ → α, (∀ a, ∃ j < Fintype.card α, f j = a) ∧
      (∀ j < Fintype.card α, ∀ k < j, f k ≠ f j) ∧
      (∀ j < Fintype.card α, 0 < j → ∃ p < j, T.Adj (f p) (f j)) := by
  obtain ⟨f,hr,hp⟩ := extend_visits h (le_refl _)
  refine ⟨f,?_,hr,hp⟩
  have he : (range (Fintype.card α)).image f = univ := by
    apply eq_univ_of_card
    refine (card_image_iff.mpr ?_).trans (card_range _)
    intro i hi j hj hEq
    rcases lt_trichotomy i j with hlt | h | hgt
    · exact False.elim (hr j (mem_range.mp hj) i hlt hEq)
    · exact h
    · exact False.elim (hr i (mem_range.mp hi) j hgt hEq.symm)
  intro a
  obtain ⟨i,hi,ha⟩ := mem_image.mp (he.symm ▸ mem_univ a :
    a ∈ (range (Fintype.card α)).image f)
  exact ⟨i,mem_range.mp hi,ha⟩

end BoundaryDomains.Bounds.Bag
