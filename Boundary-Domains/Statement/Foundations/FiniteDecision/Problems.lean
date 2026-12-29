import Statement.Foundations.FiniteDecision.TermCode
import Mathlib.Computability.TuringMachine.Computable

/-! # Typed polynomial reductions and the existential theory of the reals -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

structure Problem where
  Input : Type
  write : Input → List Bool
  yes : Input → Prop

def StepReduction (A B : Problem) : Prop :=
  Function.Injective A.write ∧ Function.Injective B.write ∧
  ∃ f : A.Input → B.Input, Nonempty (Turing.TM2ComputableInPolyTime A.write B.write f) ∧
    ∀ a, A.yes a ↔ B.yes (f a)

/-- A finite pipeline of polynomial-time machines. Each intermediate word
is a valid instance of the next problem. -/
def Reduces (A B : Problem) : Prop := Relation.ReflTransGen StepReduction A B

def feasibility : Problem := ⟨Term,expressionCode,ZeroExists⟩

def inversion : Problem := ⟨Inversion,inversionCode,yesInversion⟩

def ratioProblem (real : Bool) : Problem := ⟨Graph,graphCode,reachesRatio real⟩

def InExistsReal (A : Problem) : Prop := Reduces A feasibility

def CompleteExistsReal (A : Problem) : Prop :=
  InExistsReal A ∧ ∀ B, InExistsReal B → Reduces B A

/-- The source hardness theorem for ETR-INV, with no reference to graph scores. -/
def InversionHardness : Prop := Reduces feasibility inversion

end BoundaryDomains.FiniteTest
