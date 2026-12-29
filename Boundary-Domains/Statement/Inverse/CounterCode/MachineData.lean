import Statement.Inverse.CounterCode.JourneyData

import Statement.Inverse.Printer.RequestData

/-! # Restricting the registers to the addresses used by finite control -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {Q : Type} [Fintype Q] (f : Q → Instruction Q)

def width := univ.sup (fun x => (f x).addr)+1

def port (x : Q) : Fin (width f) :=
  ⟨(f x).addr,Nat.lt_succ_of_le (le_sup (f:=fun y => (f y).addr) (mem_univ x))⟩

def machine (x : Q) : Machine Q (Fin (width f)) where
  entry := x
  ask := port f
  target := fun z => (f z.1).next z.2
  motion := fun z => (f z.1).motion

def ink (z : Q × Bool) := (f z.1).label

def snapshot (x : Q) (s : File) : State Q (Fin (width f)) :=
  (x,fun i => s i.val)

def slice (g : ℕ → Mark) (a n : ℕ) := (List.range n).map (fun j => g (a+j))

abbrev CPU (p : Cmd) := (Option (Option (block p).PC))

def engine (p : Cmd) := machine (close (block p)) none

def tag (p : Cmd) := ink (close (block p))

def printer (p : Cmd) := output (engine p) (tag p)

end BoundaryDomains.Counter
