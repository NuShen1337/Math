import Theoretical.Inverse.CounterCode.SeqRun

/-! # A loop invariant with a prescribed number of successful tests -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem loop_invariant {I : ℕ → File → Prop}
    (guard : ∀ j ≤ n, ∀ s, I j s → (s i=0 ↔ j=n))
    (step : ∀ j < n, ∀ s, I j s → ∃ t, Does p s t ∧ I (j+1) t)
    (hs : I a s) (hb : a+b=n) :
    ∃ t, Does (.loop i p) s t ∧ I n t := by
  induction b generalizing a s with
  | zero =>
    rw [Nat.add_zero] at hb
    subst a
    exact ⟨_,Does.done ((guard _ le_rfl _ hs).mpr rfl),hs⟩
  | succ b ih =>
    have h : a<n := by omega
    obtain ⟨t,ht,hi⟩ := step a h s hs
    obtain ⟨u,hu,he⟩ := ih hi (by omega)
    exact ⟨u,.more (mt (guard _ h.le _ hs).mp h.ne) ht hu,he⟩

theorem complete_loop {I : ℕ → File → Prop}
    (guard : ∀ j ≤ n, ∀ s, I j s → (s i=0 ↔ j=n))
    (step : ∀ j < n, ∀ s, I j s → ∃ t, Does p s t ∧ I (j+1) t)
    (hs : I 0 s) :
    ∃ t, Does (.loop i p) s t ∧ I n t :=
  loop_invariant guard step hs (Nat.zero_add n)

end BoundaryDomains.Counter
