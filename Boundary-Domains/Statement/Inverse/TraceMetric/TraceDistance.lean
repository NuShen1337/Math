import Statement.Inverse.FiniteTrace.FactorDataII

/-! # The trace norm and real part of the trace pairing -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

def lengthTwo (τ : R → ℂ) (X : R) := Real.sqrt (squareTwo τ X)

def pairing (τ : R → ℂ) (X Y : R) := (τ (star X * Y)).re

def trialLeft (b : Bool) (X Y : R) := if b then X*Y else X*Y-Y*X

def excess (τ : R → ℂ) (b : Bool) (X Y : R) :=
  lengthTwo τ (trialLeft b X Y) - (if b then lengthTwo τ Y else 0)

end BoundaryDomains.Tracial
