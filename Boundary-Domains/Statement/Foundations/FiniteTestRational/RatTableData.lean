import Statement.Foundations.FiniteTestRational.IntegerResidual
import Statement.Foundations.Experiments.Resources

/-! # Exact verification with one denominator for the supplied table -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def subfield (real : Bool) : Coeff := if real then .rational else .gaussian

def unpack (b : ℕ) (U : IntBlock d) : Square d := (b:ℂ)⁻¹ • scalarMap U

def rationalTable (b : ℕ) (U : V → IntBlock d) : Table V d :=
  fun v => unpack b (U v)

def IntegralSigns (real : Bool) (b : ℕ) (U : IntBlock d) : Prop :=
  Uᴴ = U ∧ U*U = (b:GaussianInt) • U ∧
    (real = true → ∀ i j, (U i j).im = 0)

def verified [Fintype V] (real : Bool) (E : V → V → Prop) (b p q : ℕ) (t : ℚ)
    (U : V → IntBlock d) : Prop :=
  (∀ x, IntegralSigns real b (U x)) ∧
  (∀ x y, E x y → integerTest ((q:GaussianInt) • (U x * U y)) (p*b*b)) ∧
  t*d*b ≤ ∑ x, (((U x).trace.re : ℤ) : ℚ)

def Boxed (b : ℕ) (U : V → IntBlock d) : Prop :=
  ∀ x i j, |(U x i j).re| ≤ (b:ℤ) ∧ |(U x i j).im| ≤ (b:ℤ)

end BoundaryDomains.FiniteTest
