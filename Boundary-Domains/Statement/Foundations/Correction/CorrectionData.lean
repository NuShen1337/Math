import Statement.Foundations.Reader.ReaderGraph
import Statement.Inverse.Compiler.OccurrenceData
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # A large frame sharing its first axis with one reader per remaining axis -/

noncomputable section
namespace BoundaryDomains.Correction

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k d n s : ℕ} {I : Type} {F : Coeff} {z : ℝ}

abbrev Site (k : ℕ) := Fin (k+1) ⊕ (Fin k × Vertex)

def selected (i : Bool) : Vertex := block .r₁ (.inl (i,false))

def atPair (j : Fin k) (v : Vertex) : Site k :=
  if v = selected false then .inl 0
  else if v = selected true then .inl j.succ else .inr (j,v)

def tests (u v : Site k) : Prop :=
  (∃ i j : Fin (k+1), i ≠ j ∧ u = .inl i ∧ v = .inl j) ∨
    ∃ j a b, edge a b ∧ u = atPair j a ∧ v = atPair j b

abbrev Occ (k n : ℕ) :=
  (Fin (n-4) ⊕ (Fin k × Fin n)) ⊕ (Fin k × Prompt × Slot × Fin n)

def label : Occ k n → Site k
  | .inl (.inl _) => .inl 0
  | .inl (.inr (i,_)) => .inl i.succ
  | .inr (j,p,a,_) => atPair j (block p a)

def graph (k n : ℕ) : SimpleGraph (Occ k n) :=
  SimpleGraph.fromRel (Compiler.byOccurrence tests label)

def cap (k n : ℕ) := n*(1+k*Fintype.card Prompt)

def lost (P : Table (Site k) d) :=
  ∑ j : Fin k, ∑ p : Prompt, (d - totalRank (P ∘ atPair j ∘ block p))

def readLoss (T : Table Vertex d) :=
  ∑ p : Prompt, (d - totalRank (T ∘ block p))

end BoundaryDomains.Correction
