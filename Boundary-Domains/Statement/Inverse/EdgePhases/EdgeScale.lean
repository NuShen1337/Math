import Statement.Foundations.GroupProgram.GroupLists
import Statement.Inverse.Paths.PathData

/-! # The number of terms times the number of occupied coordinates -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Reader Program RankCost Short Compiler RootTable
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

def calibration {V : Type} (p : Row V) := p.terms * (1 + Fintype.card (Step p))

def edgeWidth {a b n : ℕ} : Test a b n → ℕ
  | .inr (.inr (.inr ())) => 30
  | _ => 8

end BoundaryDomains.Phase
