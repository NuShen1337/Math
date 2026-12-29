import Statement.Foundations.EtrInput.BitRecords
import Statement.Foundations.FiniteDecision.Problems

/-! # ETR-INV over arbitrary binary variable names -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

abbrev Row := Clause Bits

abbrev Rows := List Row

def field (r : Row) (j : ℕ) : Bits :=
  match r with
  | .one x => x
  | .plus x y z => if j = 0 then x else if j = 1 then y else z
  | .inv x y => if j = 0 then x else y

def tag : Row → Bits
  | .one _ => [false,false]
  | .plus _ _ _ => [false,true]
  | .inv _ _ => [true,false]

def rowWord (r : Row) : Bits :=
  tag r ++ fieldCode (field r 0) ++ fieldCode (field r 1) ++ fieldCode (field r 2)

def write (p : Rows) := unitCode p.length ++ p.flatMap rowWord

def satisfies (p : Rows) : Prop :=
  ∃ x : Bits → ℝ, (∀ i, 1/2 ≤ x i ∧ x i ≤ 2) ∧ ∀ c ∈ p, Clause.holds x c

def boundedInversion : Problem := ⟨Rows,write,satisfies⟩

def slot (p : Rows) (j : ℕ) : Bits :=
  if hj : j / 3 < p.length then field p[j/3] (j%3) else []

def beginField (w : Bits) (i j : ℕ) := (afterField w)^[j%3] (i+2)

def endRow (w : Bits) (i : ℕ) := (afterField w)^[3] (i+2)

def beginRow (p : Rows) := start rowWord (unitCode p.length) p

end BoundaryDomains.EtrInput
