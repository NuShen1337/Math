import Statement.Inverse.Neutral.NeutralData
import Statement.Inverse.Construction.Definitions

/-! # Rational data for the successive readings -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

def dropRat (p : ℕ) (x : ℚ) : ℚ := (2*stepRat p)*x^p

def readRat (p q : ℕ) (x h : ℚ) : ℚ :=
  (1-stepRat p)*x^q + stepRat p*x^(2*p)*h

structure Trajectory (p q : ℕ) where
  ρ : ℕ → ℚ
  r : ℕ → ℚ
  h : ℕ → ℚ
  start : ρ 0 = 1
  positive : ∀ j, 0 < ρ j
  bounded : ∀ j, ρ j ≤ 1
  site : ∀ j, 0 < r j ∧ r j ≤ 1 ∧ 0 ≤ h j ∧ h j ≤ 1
  reading : ∀ j, ρ j = readRat p q (r j) (h j)
  next : ∀ j, ρ (j+1) = ρ j - dropRat p (r j)

def Trajectory.error (a : Trajectory p q) (j : ℕ) : ℝ :=
  (a.ρ j : ℝ) - (a.ρ (j+1) : ℝ)

def Trajectory.values (a : Trajectory p q) (N : ℕ) (i : Fin (2^N)) : ℚ :=
  a.ρ (level N (i.val+1))

def Trajectory.nextValues (a : Trajectory p q) (N : ℕ) (i : Fin (2^N)) : ℚ :=
  a.ρ (level N (i.val+1)+1)

end BoundaryDomains.Clock
