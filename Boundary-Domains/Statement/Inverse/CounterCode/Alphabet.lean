import Statement.Inverse.CounterCode.Commands
import Mathlib.Computability.Partrec

/-! # Coding a finite tape alphabet -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

instance : Fintype Action where
  elems := {.pause,.clear,.incX,.incY,.incZ,.halve,.reset,.take,.post,
    .shift,.square,.edge,.question,.certify}
  complete := by intro i; cases i <;> simp

instance : Primcodable Action :=
  Primcodable.ofEquiv (Fin (Fintype.card Action)) (Fintype.equivFin _)

def testAt (W : ℕ → List Action) (a : Action) (z : ℕ × ℕ) : ℕ :=
  if (W z.1)[z.2]?=some a then 1 else 0

def sing (r : ℕ) (a : Action) := Cmd.loop r (.act r .dec a)

def scroll (p : Cmd) := Cmd.loop 1 (.seq p (.seq (bump 2) (lower 1)))

def typeRow (n p : Cmd) := Cmd.seq n (.seq (clear 2) (.seq (scroll p) (bump 0)))

end BoundaryDomains.Counter
