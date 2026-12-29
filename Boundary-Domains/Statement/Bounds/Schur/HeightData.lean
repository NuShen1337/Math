import Statement.Bounds.Schur.ComplexRows

/-! # Bit lengths and a common Gaussian integer multiple -/

namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

def width (q : ℚ) : ℕ :=
  max q.num.natAbs.size q.den.size

def inputBits [Fintype V] (M : Data V) : ℕ :=
  univ.sup (fun p : V × V => max (width (M.1 p.1 p.2)) (width (M.2 p.1 p.2)))

def common [Fintype V] (M : Data V) : ℕ :=
  ∏ e : V × V, (M.1 e.1 e.2).den * (M.2 e.1 e.2).den

def numerator (c : ℕ) (q : ℚ) : ℤ :=
  q.num * (↑(c/q.den) : ℤ)

def integral [Fintype V] (M : Data V) : Matrix V V GaussianInt :=
  Matrix.of fun i j =>
    ⟨numerator (common M) (M.1 i j), numerator (common M) (M.2 i j)⟩

def clearExp (n L : ℕ) : ℕ := 2*L*(n*n)

def entryExp (n L : ℕ) : ℕ := L + clearExp n L + 1

def minorExp (n L : ℕ) : ℕ := (n+1)*(n+1) + entryExp n L * (n+1)

/-- The extra bit covers equality with a power of two. -/
def stateBits (n L : ℕ) : ℕ := minorExp n L + clearExp n L + 1

def workBits (n L : ℕ) : ℕ := 6*stateBits n L+2

end BoundaryDomains.Bounds.Schur
