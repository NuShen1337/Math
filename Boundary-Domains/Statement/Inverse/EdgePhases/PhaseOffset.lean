import Statement.Inverse.EdgePhases.EdgeScale
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Phase interpolation along the stored suffixes of a word -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Reader Program RankCost Short Compiler RootTable
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

def rotation (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

def bump (n : ℕ) (β : ℝ) (k : ℕ) : ℂ :=
  rotation (((n+1-k : ℕ) : ℝ) * (β / (n+1 : ℝ)))

def shifted {d : ℕ} (b n : ℕ) (w : Text) (T U V : RootTable.Table d)
    (Z : Square d) (β : ℝ) : BoundaryDomains.Table (Register b n) d
  | .inl l => (tableAt T U V l.val.1 l.val.2).val
  | .inr (.inl i) => Z^(i.val+1)
  | .inr (.inr (_,k)) => bump n β (k.val+1) • tailValue T U V w (k.val+1)

end BoundaryDomains.Phase
