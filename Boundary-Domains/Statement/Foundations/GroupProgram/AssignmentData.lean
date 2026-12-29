import Statement.Foundations.GroupProgram.OccurrenceData

/-! # Reading group elements as units, with the given adjoint as inverse -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

variable {X : BoundaryDomains.Table (Register b n) d}

def readTable (hx : Feasible F X) (i : Fin 3) : Table d := fun g =>
  if h : g = 1 then 1 else
    let v : Register b n := .inl ⟨key i g,i,g,h,rfl⟩
    ⟨X v, (X v)ᴴ, (hx v).1.2, (hx v).1.1⟩

def target (X : BoundaryDomains.Table (Register b n) d) := X (.inr (.inl 0))

def totalBill (a : ℕ) (w : Text) (X : BoundaryDomains.Table (Register b n) d) :=
  a * tableBill X + (∑ i : Fin b, wordBill w X i) + powerBill X

def wordError (T U V : Table d) (w : Text) (Z : Sq d) :=
  (Z - tailValue T U V w 0).rank

def expense (a b : ℕ) (T U V : Table d) (w : Text) (Z : Sq d) : ℕ :=
  a * errorSum T U V + b * wordError T U V w Z + (quartic Z).rank

end BoundaryDomains.RootTable
