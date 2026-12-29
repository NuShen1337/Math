import Paper.Foundations.RealInput.RealOrder
import Paper.Foundations.EffectiveCuts.ThresholdLevels
import Theoretical.Foundations.FiniteTest.EncodeOrder

/-! # Diagonal threshold tests with only real closed field decision supplied -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem dyadic_comparisons (r : RealInput.Ordinary) :
    PiTwo StrictHigh ∧ PiTwo High ∧ PiTwo GapHigh := by
  have q := RealInput.finite_order r
  exact ⟨strict_level q,high_level q,gap_level q⟩

end BoundaryDomains.Effective
