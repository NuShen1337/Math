import Statement.Foundations.FiniteDecision.CircuitImages
import Statement.Foundations.FiniteDecision.Problems

/-! # Polynomial envelopes for the two word maps -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open Polynomial

def rowCurve : Polynomial ℕ :=
  C 1 + C 1200 * ((X + C 1)*(X + C 1) + (X + C 1))

def graphCurve : Polynomial ℕ :=
  C 11 * (C (2^100) * (C 1 + rowCurve) *
    (C 2600 + C 5*(X+C 1) + C 600*rowCurve) + rowCurve)

def outputCurve : Polynomial ℕ := graphCurve + C 1 + graphCurve * graphCurve

def lengthCurve : Polynomial ℕ := C 10 + C 2*X + C 2*C 22 +
  C (literalSize 0) + C (literalSize 1) + C (literalSize (-1)) +
  C (literalSize 0) + C (literalSize 0) + C 2*X + C 25

def termCurve : Polynomial ℕ :=
  C 8 * ((lengthCurve+C 1) * (C 64*(lengthCurve+C 1))^13)

end BoundaryDomains.FiniteTest
