import Statement.Inverse.RealWeights.WeightedDigits
import Theoretical.Foundations.OracleValues.ReadBasic

/-! # Effective sampling of real terms according to oracle bits -/

noncomputable section
namespace BoundaryDomains.Digit

open Effective Finset Filter
open scoped Classical Topology

variable {A : Type} [Alphabet A] {X : Oracle} {W : ℕ → ℝ} {B : ℕ → Prop} {x c : ℝ}

theorem mask {u : A → ℝ} {p : A → Prop}
    (hu : Measures X u) (hp : Computes X p) : Measures X (fun a => if p a then u a else 0) := by
  obtain ⟨r,hr,he⟩ := hu
  refine ⟨_,(hp.comp Run.fst).ite hr (Run.const 0),fun a k => ?_⟩
  by_cases h : p a
  · simpa only [h,ite_true] using he a k
  simp only [h,ite_false,Rat.cast_zero,sub_self,abs_zero]
  positivity

theorem chosen_measure (hw : Measures X W) (hp : Computes X B) : Measures X (chosen W B) := by
  exact mask hw hp

end BoundaryDomains.Digit
