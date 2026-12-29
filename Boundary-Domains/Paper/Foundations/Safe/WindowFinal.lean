import Paper.Foundations.RealInput.RealOrder
import Paper.Foundations.Safe.SuppliedWindow
import Paper.Foundations.GameCoding.HaltingGraphs
import Theoretical.Foundations.FiniteTest.EncodeOrder
import Paper.Foundations.Safe.SafeEquivalence

/-! # The supplied-window theorem and the common-index theorem -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem supplied_window_degree (h : MIPHalting) (r : RealInput.Ordinary) :
    SuppliesCaps jump ∧
    (∀ Y : Oracle, SuppliesCaps Y ↔ Run Y jump) ∧
    (∀ Y : Oracle, UnitCaps Y ↔ Run Y jump) ∧
    ∀ Y : Oracle, SoftCaps Y ↔ Run Y jump := by
  obtain ⟨_,hh⟩ := h.separated
  exact supplied_window hh (RealInput.finite_order r)

theorem safe_window (U : UnitGraph) (r : RealInput.Ordinary) (hx : Run X jump) :
    (Measures X Graph.a ↔ Safe U X) ∧
    (Measures X Graph.a ↔ Lists X (fun p => ¬Low p)) ∧
    (Measures X Graph.a ↔ Lists X (fun p => ¬Perfect p)) ∧
    (Measures X Graph.a ↔ Lists X (fun T => ¬Equality T)) := by
  exact safe_equivalence U (RealInput.finite_order r) hx

end BoundaryDomains.Effective
