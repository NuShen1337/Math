import Statement.Inverse.PhaseRates.RateData
import Statement.Inverse.Programs.ProgramData

/-! # Reachable residues under an order budget -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology Real RootTable Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n a B k d : ℕ} {D : Set ℕ} {t : ℝ}

def reached (D : Set ℕ) (a B k : ℕ) [NeZero a] : Finset (ZMod a) :=
  univ.filter fun r => ∃ d ∈ D, d ≤ k*B ∧ (d : ZMod a) = r

def zeroOrders {V J : Type} (F : Coeff) (L : J → Expr V) (t : ℝ) : Set ℕ :=
  {d | ∃ X : BoundaryDomains.Table V d, Feasible F X ∧ ∀ j, ‖eval X (L j)‖ ≤ t}

end BoundaryDomains.Phase
