import Theoretical.Foundations.Busy.LabelPadding
import Theoretical.Foundations.Oracle.LimitFind

/-! # Finite queries for the base branch -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {R : A × ℕ → Prop} {w : A → ℕ}

theorem minimum_run (h : Computes X R) (hw : ∀ a, R (a,w a))
    (hm : ∀ a j, R (a,j) → w a ≤ j) : Run X w := by
  obtain ⟨f,hf,hf'⟩ := h.minimum (fun a => ⟨_,hw a⟩)
  exact hf.ext (fun a => le_antisymm ((hf' a).2 (w a) (hw a)) (hm _ _ (hf' a).1))

end BoundaryDomains.Effective
