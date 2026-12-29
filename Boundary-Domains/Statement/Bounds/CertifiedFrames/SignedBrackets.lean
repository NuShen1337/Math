import Statement.Bounds.CertifiedFrames.RationalSamples
import Statement.Inverse.AlgebraicInput.RootMeaning
import Mathlib.Data.Nat.Log

/-! # Oriented real root codes and executable interval bisection -/

namespace BoundaryDomains.Bounds.FrameCode

open Isolator

def Oriented (A : Data) (x : ℝ) : Prop :=
  Defines A x ∧
  ∀ q : ℚ, A.lo ≤ q → q ≤ A.hi → (atRat A.p q < 0 ↔ (q : ℝ) < x)

def cut (A : Data) (b : ℚ × ℚ) : ℚ × ℚ :=
  let q := (b.1+b.2)/2
  if atRat A.p q < 0 then (q,b.2) else (b.1,q)

def box (A : Data) : ℕ → ℚ × ℚ
  | 0 => (A.lo,A.hi)
  | n+1 => cut A (box A n)

def digits (A : Data) : Sample :=
  fun n => (box A (Nat.clog 2 (refineBy (A.hi-A.lo) n + 1))).1

end BoundaryDomains.Bounds.FrameCode
