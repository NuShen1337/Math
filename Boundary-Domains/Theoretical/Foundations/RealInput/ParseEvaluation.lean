import Theoretical.Foundations.RealInput.TableBuilder
import Theoretical.Foundations.EtrInput.SyntaxEquations
import Theoretical.Foundations.Oracle.AtomLogic

/-! # One root test on the literal word for each natural input -/

noncomputable section
namespace BoundaryDomains.RealInput

open EtrInput Effective FiniteTest
open scoped Classical

variable {A : Type} [Primcodable A]

theorem test_equivalence (n : ℕ) :
    translate n = text (rewrite (read n)) ∧
      (ZeroExists (read n) ↔ root (rewrite (read n))) :=
  ⟨rfl,equation_iff _⟩

theorem ordinary_machine {d : Bits → Bool} (h : Computable d) :
    Computable (fun i => d (translate i)) :=
  h.comp primitive_translation.to_comp

theorem effective_test (d : Bits → Bool) (hd : Computable d)
    (h : ∀ p, d (text p) = true ↔ root p) :
    Computes Zero (fun i : ℕ => ZeroExists (read i)) := by
  have hc := Computable.cond (ordinary_machine hd) (Computable.const (0:ℕ)) (Computable.const 1)
  apply (Run.of_computable hc).ext
  intro i
  have he : d (translate i) = true ↔ ZeroExists (read i) := by
    rw [(test_equivalence i).1,h,(test_equivalence i).2]
  simp only [flag,Bool.cond_eq_ite,he]

end BoundaryDomains.RealInput
