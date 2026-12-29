import Statement.Bounds.CertifiedFrames.FrameSearch

/-! # Exact integer cofactors and reconstruction of the rational output -/

namespace BoundaryDomains.Bounds.FrameCode

open Matrix
open scoped Matrix

variable {d r : ℕ}

def expand : (r : ℕ) → Block ℤ r r → ℤ
  | 0, _ => 1
  | r+1, A => ∑ j : Fin (r+1), (-1)^j.val * A 0 j *
      expand r (A.submatrix Fin.succ j.succAbove)

def cofactors (A : Block ℤ r r) : Block ℤ r r :=
  Matrix.of fun i j => expand r (A.updateRow j (Pi.single i 1))

def reconstruct (W : Block ℤ d r) : Block ℚ d d :=
  let G := Wᵀ * W
  let Z := W * cofactors G * Wᵀ
  Matrix.of fun i j => (Z i j : ℚ) / expand r G

def output (A : Grid d d) (h : Ready r A) (N : ℕ) : Block ℚ d d :=
  reconstruct (integerFrame (frame A h) N)

end BoundaryDomains.Bounds.FrameCode
