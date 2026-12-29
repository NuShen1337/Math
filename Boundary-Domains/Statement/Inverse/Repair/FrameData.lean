import Statement.Inverse.GraphScore.BillData
import Statement.Inverse.Repair.QuestionData

/-! # Local deficits and the ten arms of an axis frame -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

abbrev AllFrames (L : J → Row V) (d : ℕ) :=
  Choices (Hold (Core L) (Trial L)) (Option (Trial L)) d

def missing (L : J → Row V) (P : Table (Node L) d) (j : J) : ℕ :=
  ∑ b : Bill (L j), markLost (setup L).layout P (markAt L j b)

def ChargedRow (L : J → Row V) (P : Table (Node L) d) (z : ℝ) (a : Allowance) (j : J) : Prop :=
  ∀ b, Charged (setup L).layout P z a (markAt L j b)

def StarCost {R K : Type} (D : Layout R K) (P : Table (Site R K) d) (z : ℝ)
    (a : Allowance) (k : K) : Prop :=
  ∀ i : Fin 10, ∃ r, D.host r = k ∧ D.pair r = privatePair i ∧ ReaderCost D P z a r

def activeTest (L : J → Row V) (j : J) (u : Trial L) : Prop :=
  ∃ x : RowTrial (L j), trialAt L j x = u

def activeReader (L : J → Row V) (j : J) (r : Core L) : Prop :=
  ∃ x : RowCore (L j), coreAt L j x = r

end BoundaryDomains.Compiler
