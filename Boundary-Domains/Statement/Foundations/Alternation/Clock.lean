import Statement.Foundations.Alternation.Transcript
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log

/-! # Clock, marker and test coordinates for an explicit input graph -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

def width (n : ℕ) := Nat.clog 2 n + 2

abbrev Slot (n : ℕ) := Fin (width n) ⊕ₗ (Fin n ⊕ₗ Fin n)

def tick (i : Fin (width n)) : Slot n := toLex (.inl i)

def mark (i : Fin n) : Slot n := toLex (.inr (toLex (.inl i)))

def test (i : Fin n) : Slot n := toLex (.inr (toLex (.inr i)))

def rules (n : ℕ) : Signs (Slot n) where
  pos a b := ∃ i, a = mark i ∧ b = test i
  neg a b := (∃ i j, a = tick i ∧ b = tick j ∧ i < j) ∨
    (∃ i j, a = tick i ∧ b = mark j) ∨ ∃ i, a = mark i ∧ b = test i

def binary (n a : ℕ) : Fin (width n) → Bool :=
  if h : a < 2^width n then
    ofLex ((Fintype.orderIsoFinOfCardEq (Lex (Fin (width n) → Bool))
      (by simp : Fintype.card (Lex (Fin (width n) → Bool)) = 2^width n)) ⟨a,h⟩)
  else fun _ => false

def record (a : ℕ) (m b : Fin n → Bool) : Word (Slot n) :=
  fun i => Sum.elim (binary n a) (fun j => Sum.elim m b (ofLex j)) (ofLex i)

def start (X : SimpleGraph (Fin n)) (i : Fin n) : Word (Slot n) :=
  record (2*i.val+1) (fun j => decide (j ≠ i ∧ ¬ X.Adj i j)) (fun j => decide (j = i))

def stop (i : Fin n) : Word (Slot n) :=
  record (2*i.val+2) (fun _ => true) (fun _ => false)

def output (X : SimpleGraph (Fin n)) (x : Word (Slot n)) : Bool :=
  decide (∃ i, x = start X i)

abbrev Blocks (X : SimpleGraph (Fin n)) := Flip (rules n) (output X)

def encoded (X : SimpleGraph (Fin n)) : SimpleGraph (Blocks X) := conflict (rules n) (output X)

end BoundaryDomains.Flips
