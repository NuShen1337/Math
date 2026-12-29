import Statement.Foundations.Correction.CorrectionData
import Statement.Foundations.Coefficients.EntriesData

/-! # Four prescribed coordinate lines with the remaining coordinates in one filler -/

noncomputable section
namespace BoundaryDomains.Correction

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k d n s : ℕ} {I : Type} {F : Coeff} {z : ℝ}

def line (i : Fin d) : Square d := Matrix.single i i 1

def unitCol (i : Fin d) : Block ℂ d 1 := Matrix.single i 0 1

def enumerate : Answer → Fin 4
  | (false,false) => 0
  | (true,false) => 1
  | (false,true) => 2
  | (true,true) => 3

def indices (h : 4 ≤ k+1) (j : Fin k) (a : Answer) : Fin (k+1) :=
  Equiv.swap (Fin.castLE h 1) j.succ (Fin.castLE h (enumerate a))

def activeLines (f : Answer → Fin d) : Question d := fun a => line (f a)

def completed (A : Question d) : Table Slot d
  | .inl a => A a
  | .inr i => if i = 0 then 1 - ∑ a, A a else 0

def assemblePairs (Y : Fin k → Table Vertex (k+1)) : Table (Site k) (k+1)
  | .inl i => line i
  | .inr (j,v) => Y j v

end BoundaryDomains.Correction
