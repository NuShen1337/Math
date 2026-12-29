import Statement.Foundations.Correction.CorrectionData
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The variable-width frame of Lemma 28.1 with k spare axes -/

section
namespace BoundaryDomains.PrintedCorrection

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator

variable {k d n s : ℕ} {F : Coeff} {z : ℝ}

abbrev Positions (k : ℕ) := Answer ⊕ Fin k

abbrev Arm (k : ℕ) := Fin (k+3)

abbrev Main (k : ℕ) := Fin (k+4)

abbrev Site (k : ℕ) := Main k ⊕ (Arm k × Prompt × Answer)

abbrev Extra := {p : Prompt // p ≠ .r₁}

def slot (j : Arm k) : Positions k → Main k
  | .inl (false,false) => 0
  | .inl (true,false) => j.succ
  | .inl (false,true) => (j.succAbove 0).succ
  | .inl (true,true) => (j.succAbove 1).succ
  | .inr i => (j.succAbove i.succ.succ).succ

def row (j : Arm k) (p : Prompt) : Positions k → Site k
  | .inl a => if p = .r₁ then .inl (slot j (.inl a)) else .inr (j,p,a)
  | .inr i => .inl (slot j (.inr i))

def tests (u v : Site k) : Prop :=
  (∃ i j : Main k, i ≠ j ∧ u = .inl i ∧ v = .inl j) ∨
  (∃ j p i t, i ≠ t ∧ u = row j p i ∧ v = row j p t) ∨
  (∃ (j : Arm k) (q : Fin contacts.length) (r t w : Bool),
    let c := contacts.get q
    u = row j c.row (.inl (position c.left r t)) ∧
    v = row j c.column (.inl (position c.right (!r) w)))

end BoundaryDomains.PrintedCorrection
