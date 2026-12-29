import Theoretical.Foundations.LoopMachine.RapidCosts

/-! # Chaining uniform time bounds -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

open Polynomial

variable {A D : Type} {m n : A → ℕ} {s t u v : A → Store}

theorem Can.of_bound (c : Command) (hn : Small m n)
    (h : ∀ x, ∃ k, k ≤ n x ∧ Runs c (s x) (t x) k) : Can m s t := by
  obtain ⟨p,hp⟩ := hn
  refine ⟨c,p,fun x => ?_⟩
  obtain ⟨k,hk,hr⟩ := h x
  exact ⟨k,hk.trans (hp x),hr⟩

theorem Can.exact_time (c : Command) (hn : Small m n)
    (h : ∀ x, Runs c (s x) (t x) (n x)) : Can m s t :=
  Can.of_bound c hn fun x => ⟨_,le_rfl,h x⟩

theorem Can.replace (h : Can m s t) (hs : ∀ x, s x = u x)
    (ht : ∀ x, t x = v x) : Can m u v := by
  rw [← funext hs, ← funext ht]
  exact h

theorem Can.finish (h : Can m s t) (ht : ∀ x, t x = u x) : Can m s u := by
  rw [← funext ht]
  exact h

theorem Can.view (h : Can m s t) (g : D → A) :
    Can (fun x => m (g x)) (fun x => s (g x)) (fun x => t (g x)) := by
  obtain ⟨c,p,hp⟩ := h
  exact ⟨c,p,fun x => hp (g x)⟩

theorem Can.thenDo (h : Can m s t) (g : Can m t u) : Can m s u := by
  obtain ⟨c,p,hp⟩ := h
  obtain ⟨d,q,hq⟩ := g
  refine ⟨.seq c d,C 1+p+q,fun x => ?_⟩
  obtain ⟨j,hj,hc⟩ := hp x
  obtain ⟨k,hk,hd⟩ := hq x
  refine ⟨_,?_,.seq hc hd⟩
  simp only [eval_add,eval_C]
  omega

end BoundaryDomains.Bounded.Stack
