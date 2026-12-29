import Theoretical.Inverse.SeriesDegrees.FiniteArrays
import Theoretical.Foundations.Oracle.BoolSearch

/-! # Uniform enumeration of lower certificates for finite prefixes -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Controller Finset

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

theorem finite_certificate_search {v : A → ℕ → ℝ}
    (h : Lists X (fun p : (A × ℕ) × ℚ => (p.2:ℝ) < v p.1.1 p.1.2)) :
    Lists X (fun w : (A × ℚ) × ℕ × ℕ =>
      (∀ j < w.2.1, (wordEntry w.2.2 j:ℝ) < v w.1.1 j) ∧
      w.1.2 < wordValue w.2.2 w.2.1) := by
  have he : Lists X (fun p : ((A × ℚ) × ℕ × ℕ) × ℕ =>
      (wordEntry p.1.2.2 p.2:ℝ) < v p.1.1.1 p.2) :=
    h.comp ((Run.fst.left.left.pair Run.snd).pair (word_run Run.fst.right.right Run.snd))
  exact (he.all_lt Run.snd.left).and
    (Run.fst.right.qlt (word_sum_run Run.snd.right Run.snd.left)).lists

end BoundaryDomains.Effective
