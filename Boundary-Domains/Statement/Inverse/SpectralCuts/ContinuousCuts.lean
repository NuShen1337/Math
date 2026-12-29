import Statement.Inverse.TraceConvergence.TraceLimits
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Continuous functions used to recover the support -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [CStarAlgebra R]

def cutLevel (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

def invAt (n : ℕ) (x : ℝ) : ℝ := (max (cutLevel n) x)⁻¹

def softAt (n : ℕ) (x : ℝ) : ℝ := invAt n x * x

def aboveAt (n : ℕ) (x : ℝ) : ℝ := max (x - cutLevel n) 0

def softCut (A : R) (n : ℕ) : R := cfc (softAt n) A

def cutInverse (A : R) (n : ℕ) : R := cfc (invAt n) A

def aboveCut (A : R) (n : ℕ) : R := cfc (aboveAt n) A

end BoundaryDomains.Tracial
