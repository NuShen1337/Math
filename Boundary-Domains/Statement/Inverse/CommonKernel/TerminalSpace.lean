import Statement.Inverse.CommonKernel.JointContacts
import Statement.Inverse.TerminalValues.IdealBonus

/-! # Joint kernel values normalized by one axis order -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

abbrev copyFintype {I R S U K : Type} [Fintype I] [Fintype R] [Fintype S]
    [Fintype U] [Fintype K] (A : Terminals I R S U) (C : Layout I R S K) (B : ℕ) :
    Fintype (A.Copies C B) := inferInstance

def jointKernel (L : J → Expr V) (X : Table V d) : Submodule ℂ (Fin d → ℂ) :=
  ⨅ j, (eval X (L j)).mulVecLin.ker

def kernelDimensions (L : J → Expr V) (d : ℕ) : Set ℝ :=
  {y | ∃ X : Table V d, Feasible .complex X ∧
    (Module.finrank ℂ (jointKernel L X):ℝ) / d = y}

def kernelScores (L : J → Expr V) (d : ℕ) : Set ℝ :=
  {y | ∃ (X : Table V d) (P : Square d), Feasible .complex X ∧ IsProjection P ∧
    (∀ j, eval X (L j) * P = 0) ∧ (P.rank:ℝ) / d = y}

end BoundaryDomains.Common
