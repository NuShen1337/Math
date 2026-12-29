import Statement.Inverse.CounterCode.StreamData

/-! # Cursor position and requests extracted from a word -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

def scan : Cursor → List Action → Cursor
  | c, [] => c
  | c, x::w => scan (advance c x) w

def offer (r : Request) := if r=.skip then [] else [r]

def report : Cursor → List Action → List Request
  | _, [] => []
  | c, x::w => offer (see c x) ++ report (advance c x) w

def encodes (w : List Action) (k : ℕ) (allowed : Request → Prop) : Prop :=
  (scan initial w).count=k ∧ ∀ x, allowed x ↔ x ∈ report initial w

end BoundaryDomains.Counter
