import Statement.Foundations.Experiments.Model
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.Nat.Factorization.Basic

/-! # A diagonal presentation of the image with integral splittings -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical

variable {d r p n : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {A : Block ℤ d d} {T : Block ℚ d d}

/-- The two splittings retain the input and output lattices, including zero directions. -/
structure Factors (A : Block R d d) (r : ℕ) where
  left : Block R d r
  right : Block R r d
  read : Block R r d
  put : Block R d r
  pivot : Fin r → R
  nonzero : ∀ i, pivot i ≠ 0
  left_inv : read * left = 1
  right_inv : right * put = 1
  recover : left * diagonal pivot * right = A

def exponent (D : Factors T.num r) (p : ℕ) (i : Fin r) : ℤ :=
  ((D.pivot i).natAbs.factorization p : ℤ) - T.den.factorization p

def pole (D : Factors T.num r) (p : ℕ) (i : Fin r) : ℕ :=
  T.den.factorization p - (D.pivot i).natAbs.factorization p

def poleSum (D : Factors T.num r) (p : ℕ) : ℕ := ∑ i, pole D p i

end BoundaryDomains.Bounds.LocalIndex
