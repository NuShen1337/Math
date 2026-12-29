import Statement.Foundations.FiniteTestRational.IntegerResidual

/-! # A computable numbering of Gaussian integers by two signed differences -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def codeValue (p : (ℕ × ℕ) × (ℕ × ℕ)) : GaussianInt :=
  ⟨(p.1.1:ℤ)-p.1.2,(p.2.1:ℤ)-p.2.2⟩

instance : Alphabet GaussianInt where
  read i := codeValue (read i)
  onto z := by
    obtain ⟨i,hi⟩ := Alphabet.onto
      ((z.re.toNat,(-z.re).toNat),(z.im.toNat,(-z.im).toNat))
    refine ⟨i,?_⟩
    change codeValue (read i) = _
    rw [hi]
    ext <;> simp only [codeValue] <;> omega

def reQ (z : GaussianInt) : ℚ := z.re

def imQ (z : GaussianInt) : ℚ := z.im

end BoundaryDomains.FiniteTest
