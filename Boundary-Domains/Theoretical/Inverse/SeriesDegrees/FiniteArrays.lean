import Statement.Inverse.SeriesDegrees.RationalWords
import Theoretical.Foundations.Oracle.BoundedSum

/-! # Coding every finite array of rational numbers -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

theorem drop_pair (x u j : ℕ) :
    dropCode (Nat.pair x u) (j+1) = dropCode u j := by
  induction j with
  | zero => simp [dropCode]
  | succ j ih => rw [dropCode,ih]; rfl

theorem word_exists (n : ℕ) (r : ℕ → ℚ) :
    ∃ u, ∀ j < n, wordEntry u j = r j := by
  induction n generalizing r with
  | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨u,h⟩ := ih (fun j => r (j+1))
    obtain ⟨x,hx⟩ := Alphabet.onto (r 0)
    refine ⟨Nat.pair x u,fun j hj => ?_⟩
    cases j with
    | zero => simp [wordEntry,dropCode,hx]
    | succ j =>
      rw [wordEntry,drop_pair]
      exact h _ (Nat.lt_of_succ_lt_succ hj)

theorem word_run {i u : A → ℕ} (hu : Run X u) (hi : Run X i) :
    Run X (fun a => wordEntry (u a) (i a)) := by
  have h : Run X (fun a => dropCode (u a) (i a)) := by
    exact hi.loop (T := fun a j => dropCode (u a) j)
      (step := fun z => z.2.2.unpair.2) hu Run.snd.right.unpair.right (fun _ _ => rfl)
  exact Run.decode.comp h.unpair.left

theorem word_sum_run {n u : A → ℕ} (hu : Run X u) (hn : Run X n) :
    Run X (fun a => wordValue (u a) (n a)) := by
  exact (word_run (hu.comp Run.fst) Run.snd).qsum hn

end BoundaryDomains.Effective
