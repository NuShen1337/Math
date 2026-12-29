import Statement.Foundations.Groups.GroupData
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.Roots

/-! # The scalar polynomial of the four-root test -/

noncomputable section
namespace BoundaryDomains.RankCost

open Complex Polynomial
open scoped Classical ComplexConjugate

def testPolynomial : ℚ[X] := X^4-X^3-X^2-X+1

def rationalAction (σ : ℂ →+* ℂ) : ℂ →ₐ[ℚ] ℂ where
  toRingHom := σ
  commutes' q := by simp

end BoundaryDomains.RankCost
