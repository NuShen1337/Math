import Statement.Foundations.GroupProgram.GroupLists
import Statement.Inverse.SharedScore.GlobalData

/-! # The finite vertex set for a main word program -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

open Compiler

/-- Share the general graph enumeration so instance search on the concrete
arrays does not have to reconstruct nested sums of reader labels. -/
abbrev graphEnumeration {I W : Type} [Fintype I] [Fintype W] (p : I → Row W) :
    Fintype (GlobalGraph p) := inferInstance

instance mainFinite (p : Test a b 718 → Row (Register b 718)) :
    Fintype (GlobalGraph p) := graphEnumeration p

end BoundaryDomains.RootTable
