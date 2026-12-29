import Statement.Foundations.FiniteTestFormula.PacketData
import Statement.Foundations.FiniteTestLoops.LoopWord

/-! # Scanning length-delimited words without decoding their numerical values -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

abbrev Bits := List Bool

def afterUnary (w : Bits) (i : ℕ) := i + (unaryAt w i + 1)

def afterField (w : Bits) (i : ℕ) := afterUnary w i + unaryAt w i

def slice (w : Bits) (i n : ℕ) : Bits :=
  List.ofFn fun j : Fin n => w[i+j.val]?.getD false

def wordAt (w : Bits) (i : ℕ) := slice w (afterUnary w i) (unaryAt w i)

def prefixBits (f : V → Bits) (h : Bits) (s : List V) (i : ℕ) := h ++ (s.take i).flatMap f

def start (f : V → Bits) (h : Bits) (s : List V) (i : ℕ) := (prefixBits f h s i).length

end BoundaryDomains.EtrInput
