import Statement.Foundations.GroupProgram.AssignmentData

/-! # The two lists on the fixed 720-letter word -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

abbrev unitCopies : ℕ := 2*wordConstant 720

def mainTests (a b : ℕ) : Test a b 718 → Expr (Register b 718) :=
  tests a b 718 (mainWord Order)

abbrev unitProgram := mainTests unitCopies 2

abbrev firstProgram := mainTests 1 1

end BoundaryDomains.RootTable
