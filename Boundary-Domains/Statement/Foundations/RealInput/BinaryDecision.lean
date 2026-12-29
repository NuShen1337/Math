import Statement.Foundations.EtrInput.FiniteVariables
import Mathlib.Computability.Primrec.List

/-! # Existential equality in the elementary language of the reals -/

noncomputable section
namespace BoundaryDomains.RealInput

open EtrInput Effective FiniteTest
open scoped Classical

variable {A : Type} [Primcodable A]

/-- The part of the language of elementary algebra used here. -/
inductive elementary : Arithmetic → Prop where
  | name (i : Bits) : elementary (.variableName i)
  | literal {q : ℚ} (h : q = 0 ∨ q = 1) : elementary (.rational q)
  | add {p q} : elementary p → elementary q → elementary (.addition p q)
  | mul {p q} : elementary p → elementary q → elementary (.product p q)

/-- Tarski, A Decision Method for Elementary Algebra and Geometry, §2,
Theorem 37, restricted to existential equalities over the real numbers. -/
def Ordinary : Prop :=
  ∃ d : Bits × Bits → Bool, Computable d ∧ ∀ p q : Arithmetic,
    elementary p → elementary q → (d (text p,text q) = true ↔ finiteEquality p q)

end BoundaryDomains.RealInput
