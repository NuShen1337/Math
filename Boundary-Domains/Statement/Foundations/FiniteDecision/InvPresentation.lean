import Statement.Foundations.FiniteDecision.ElevenData
import Statement.Inverse.Transfer.ExpressionData

/-! # Bounded real inversion and the commuting unitary presentation -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

inductive Clause (V : Type) where
  | one (i : V)
  | plus (i j k : V)
  | inv (i j : V)

def Clause.holds {R : Type} [Ring R] (x : V → R) : Clause V → Prop
  | .one i => x i = 1
  | .plus i j k => x i + x j = x k
  | .inv i j => x i * x j = 1

def Solvable (q : J → Clause V) : Prop :=
  ∃ x : V → ℝ, (∀ i, 1/2 ≤ x i ∧ x i ≤ 2) ∧ ∀ j, (q j).holds x

def affine {R : Type} [Ring R] [Algebra ℂ R] (a b : R) :=
  algebraMap ℂ R (5/4) + algebraMap ℂ R (3/8) * (a+b)

def signal (i : V) : Expr V :=
  .add (.const (5/4)) (.mul (.const (3/8)) (.add (.var i) (.adj (.var i))))

def difference (a b : Expr V) : Expr V :=
  .add a (.mul (.const (-1)) b)

def Clause.equation : Clause V → Expr (Option V)
  | .one i => difference (signal (some i)) (.const 1)
  | .plus i j k => difference (.add (signal (some i)) (signal (some j))) (signal (some k))
  | .inv i j => difference (.mul (signal (some i)) (signal (some j))) (.const 1)

abbrev Test (V J : Type) := (Option V × Option V) ⊕ Option J

def presentation (q : J → Clause V) : Test V J → Expr (Option V)
  | .inl (i,j) => difference (.mul (.var i) (.var j)) (.mul (.var j) (.var i))
  | .inr none => difference (signal none) (.const 1)
  | .inr (some j) => (q j).equation

def scalar (x : ℝ) := 5/4 + 3/4*x

def phase (x : ℝ) : ℂ := ⟨(4*x-5)/3, √(1 - ((4*x-5)/3)^2)⟩

def extended (x : V → ℝ) (i : Option V) := i.elim 1 x

def costBound (v j : ℕ) := 1 + 1200 * ((v+1)*(v+1)+(j+1))

end BoundaryDomains.FiniteTest
