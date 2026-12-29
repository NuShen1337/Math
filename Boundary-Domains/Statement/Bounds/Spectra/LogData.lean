import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Statement.Foundations.Experiments.Definitions

/-! # Two evaluations of the regularized log determinant, Volume III, Section 14 -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Filter Real Topology
open scoped Classical

variable {x y s t : ℝ}

def kernel (s x : ℝ) := log ((x+2*s)/(x+s)) / log 2

def loss (x : ℝ) := max 0 (-log x)

structure Spectrum where
  size : ℕ
  positive : 0 < size
  value : Fin size → ℝ
  nonneg : ∀ i, 0 ≤ value i
  trace : ∑ i, value i = (size:ℝ)

def mass (t : ℝ) (a : Spectrum) : ℝ :=
  (∑ i, if a.value i ≤ t then (1:ℝ) else 0) / a.size

def potential (s : ℝ) (a : Spectrum) : ℝ :=
  (∑ i, kernel s (a.value i)) / a.size

def determinant (s : ℝ) (a : Spectrum) : ℝ := ∏ i, (a.value i + s)

def pseudoDet (a : Spectrum) : ℝ := ∏ i, if a.value i = 0 then 1 else a.value i

def upper (f : Spectrum → ℝ) (S : Set Spectrum) : ℝ := sSup (f '' S)

def cost (s W : ℝ) (a : Spectrum) := W / (a.size * log (1/s))

end BoundaryDomains.Bounds.LogPotential
