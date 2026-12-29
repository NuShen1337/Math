import Statement.Inverse.KernelDecision.Packets

/-! # Encoding any finite list of coefficient and word records -/

noncomputable section
namespace BoundaryDomains.KernelDecision

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Effective Short Orbit FiniteTest
open scoped Matrix Matrix.Norms.L2Operator
variable {I V : Type} {d k j m l : ℕ}

theorem lookup_onto (n : ℕ) (f : ℕ → ℕ) :
    ∃ p : ℕ, ∀ t < n, lookup p t = f t := by
  induction n generalizing f with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨p,h⟩ := ih fun t => f (t+1)
    refine ⟨Nat.pair (f 0) p,?_⟩
    rintro (_|t) ht
    · simp [lookup]
    · rw [lookup,Nat.unpair_pair]
      exact h t (Nat.lt_of_succ_lt_succ ht)

theorem lookup_finite {n : ℕ} (f : Fin n → ℕ) :
    ∃ p : ℕ, ∀ t : Fin n, lookup p t = f t := by
  obtain ⟨p,h⟩ := lookup_onto n (fun i => if hi : i < n then f ⟨i,hi⟩ else 0)
  exact ⟨p,fun i => by simpa only [dite_eq_left i.isLt] using h i i.isLt⟩

theorem spell_word (t : ℕ) (w : Wrd (Fin k)) (hw : w.length ≤ t) :
    ∃ f : ℕ → ℕ, ∀ l j m p i a,
      (∀ s < t, get (k,l,j,m,p) i a (s+1) = f s) →
      prefixWord (k,l,j,m,p) i a t = w := by
  induction t generalizing w with
  | zero =>
    obtain rfl : w = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨fun _ => 0,fun _ _ _ _ _ _ _ => rfl⟩
  | succ t ih =>
    cases w with
    | nil =>
      obtain ⟨f,h⟩ := ih [] (Nat.zero_le _)
      refine ⟨fun s => if s=t then Nat.pair k 0 else f s,?_⟩
      intro l j m p i a hcode
      have htail := h l j m p i a fun s hs => by
        simp only [hcode s (Nat.lt_succ_of_lt hs),ite_eq_right (ne_of_lt hs)]
      simp [prefixWord,slot,hcode t (Nat.lt_succ_self _),htail,vars]
    | cons u w =>
      obtain ⟨f,h⟩ := ih w (Nat.le_of_succ_le_succ hw)
      refine ⟨fun s => if s=t then Nat.pair u.1 u.2.toNat else f s,?_⟩
      intro l j m p i a hcode
      have htail := h l j m p i a fun s hs => by
        simp only [hcode s (Nat.lt_succ_of_lt hs),ite_eq_right (ne_of_lt hs)]
      rcases u with ⟨v,b⟩
      cases b <;> simp [prefixWord,slot,hcode t (Nat.lt_succ_self _),htail,vars]

end BoundaryDomains.KernelDecision
