import Paper.Foundations.RealInput.RealOrder
import Paper.Foundations.EffectiveCuts.JointReductions

/-! # Equivalent second-level completeness criteria at the jump -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem exact_criteria (h : MNYCompression) (r : RealInput.Ordinary) :
    (Measures jump Graph.a ↔ CompletePiTwo Equality) ∧
    (Measures jump Graph.a ↔ CompletePiTwo Perfect) := by
  obtain ⟨_,hp,he⟩ := soft_jump_levels (RealInput.finite_order r)
  exact ⟨he.trans (and_iff_left (equality_hardness h)).symm,
    hp.trans (and_iff_left (perfect_hardness h)).symm⟩

end BoundaryDomains.Effective
