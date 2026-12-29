import Statement.Bounds.Schur.HeightData
import Statement.Foundations.FiniteTestRational.RatTableData

/-! # The edge test on Gaussian and ordinary integer input -/

namespace BoundaryDomains.Bounds.Schur

open Matrix FiniteTest Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {d b p q n : ℕ} {U V : IntBlock d}

def present (P : IntBlock d) : Data (Fin d) :=
  (P.map fun z => (z.re:ℚ), P.map fun z => (z.im:ℚ))

def residualCheck (P : IntBlock d) (n : ℕ) : Bool :=
  inspect (present (FiniteTest.residual P n)) (List.finRange d)

def edgeCheck (b p q : ℕ) (U V : IntBlock d) : Bool :=
  residualCheck ((q:GaussianInt) • (U*V)) (p*b*b)

abbrev IntegerArray (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

def embed (X : IntegerArray d) : IntBlock d :=
  X.map (Int.castRingHom GaussianInt)

def rational (X : IntegerArray d) : Matrix (Fin d) (Fin d) ℚ :=
  X.map (Int.castRingHom ℚ)

def symmetricTest (b p q : ℕ) (X Y : IntegerArray d) : IntegerArray d :=
  ((p:ℤ)^2*(b:ℤ)^4) • (1 : IntegerArray d) - (q:ℤ)^2 • ((X*Y)ᵀ * (X*Y))

def scaleBits (b p q : ℕ) := max b.size (max p.size q.size)

def operandExp (d L : ℕ) := d + 3*L + 2

def residualBits (d L : ℕ) := d + 2*operandExp d L + 2

end BoundaryDomains.Bounds.Schur
