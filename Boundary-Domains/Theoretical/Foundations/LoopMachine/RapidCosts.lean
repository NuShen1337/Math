import Statement.Foundations.LoopMachine.StackCost

/-! # Polynomials bounding a finite computation uniformly on its inputs -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

open Polynomial

variable {A D : Type} {m n l : A → ℕ}

theorem Small.base (m : A → ℕ) : Small m m := by
  exact ⟨X,fun _ => by rw [eval_X]⟩

theorem Small.const (k : ℕ) : Small m (fun _ => k) := by
  exact ⟨C k,fun _ => by rw [eval_C]⟩

theorem Small.mono (hn : Small m n) (h : ∀ x, l x ≤ n x) : Small m l := by
  obtain ⟨p,hp⟩ := hn
  exact ⟨p,fun x => (h x).trans (hp x)⟩

theorem Small.add (hn : Small m n) (hl : Small m l) : Small m (fun a => n a + l a) := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨q,hq⟩ := hl
  exact ⟨p+q,fun x => by rw [eval_add]; exact Nat.add_le_add (hp x) (hq x)⟩

theorem Small.mul (hn : Small m n) (hl : Small m l) : Small m (fun a => n a * l a) := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨q,hq⟩ := hl
  exact ⟨p*q,fun x => by rw [eval_mul]; exact Nat.mul_le_mul (hp x) (hq x)⟩

theorem Small.view (hn : Small m n) (g : D → A) :
    Small (fun x => m (g x)) (fun x => n (g x)) := by
  obtain ⟨p,hp⟩ := hn
  exact ⟨p,fun x => hp (g x)⟩

end BoundaryDomains.Bounded.Stack
