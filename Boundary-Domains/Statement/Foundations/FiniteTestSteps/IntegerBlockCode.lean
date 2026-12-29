import Statement.Foundations.FiniteTestSteps.IntegerAlphabet

/-! # Access to all entries of a matrix of varying finite order -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def skip : ℕ → ℕ → ℕ
  | c,0 => c
  | c,i+1 => (skip c i).unpair.2

def item (c i : ℕ) := (skip c i).unpair.1

def stored (d c : ℕ) : IntBlock d :=
  Matrix.of fun i j => read (item c (j.val+d*i.val))

def Readable {d : A → ℕ} (M : ∀ a, IntBlock (d a)) : Prop :=
  ∃ f : A × ℕ × ℕ → GaussianInt, Run Zero f ∧
    ∀ a (i j : Fin (d a)), f (a,i,j) = M a i j

end BoundaryDomains.FiniteTest
