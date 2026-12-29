import Statement.Foundations.FiniteTestRational.RatTableData

/-! # A denominator and two bounded arrays of integral coordinates -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def Common (b : ℕ) (P : Table V d) : Prop :=
  0 < b ∧ ∀ v i j, ∃ z : GaussianInt, (b:ℂ) * P v i j = (z:ℂ)

def cappedWitness [Fintype V] (real : Bool) (E : V → V → Prop) (D B p q : ℕ) (t : ℚ) : Prop :=
  ∃ d, 0 < d ∧ d ≤ D ∧ ∃ b, b ≤ B ∧ ∃ P : Table V d,
    Common b P ∧ Fits (subfield real) E ((p:ℝ)/q) P ∧ (t:ℝ) ≤ score P

def cell (d v i j : ℕ) := j + d*i + d*d*v

def numeral (m c j : ℕ) := (c / m^j) % m

def signedDigit (b c i : ℕ) : ℤ := (numeral (2*b+1) c i : ℤ) - b

def offsetValue (b r s i : ℕ) : GaussianInt := ⟨signedDigit b r i,signedDigit b s i⟩

def arrayAt (n d b r s : ℕ) : Fin n → IntBlock d :=
  fun v => Matrix.of fun i j => offsetValue b r s (cell d v i j)

def arrayLimit (n d b : ℕ) := (2*b+1)^(n*(d*d))

end BoundaryDomains.FiniteTest
