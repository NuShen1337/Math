import Statement.Inverse.GraphScore.BillData

/-! # Testing the short equations with one extra edge each -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable (L : J → Row V)

def finish (a b : Node L) : Prop :=
  (setup L).control a b ∨ ∃ j, a = Tnode L j ∧ b = Wnode L j

def lightGraph : Light L → Light L → Prop := byOccurrence (finish L) (occurrence L)

def cutW (P : Table (Node L) d) (X : Table J d) (a : Node L) :=
  match a with
  | .inl (some (.inr (.inr (j,false))),i) => if i = 0 then X j else P a
  | _ => P a

def shortCount [Fintype J] (Y : Table V m) (z : ℝ) : ℕ :=
  ∑ j, badCount ((L j).value Y) z

end BoundaryDomains.Compiler
