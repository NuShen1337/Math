import Statement.Inverse.EffectiveSharp.OrderedIndex
import Statement.Inverse.Shortening.GateData
import Statement.Inverse.Compiler.AxisData

/-! # A short row and its right-to-left steps -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

structure Row (V : Type) where
  terms : ℕ
  positive : 0 < terms
  word : Fin terms → List (Atom V)
  active : ∀ a, 0 < (word a).length
  budget : ∑ a, (word a).length ≤ 8

abbrev Step (p : Row V) := Σ a : Fin p.terms, Fin (p.word a).length

def Row.start (p : Row V) : Fin p.terms := ⟨0,p.positive⟩

def Row.last (p : Row V) (a : Fin p.terms) : Step p := ⟨a,⟨0,p.active a⟩⟩

def Row.letter (p : Row V) (x : Step p) : Atom V := (p.word x.1).get x.2

def Row.number (p : Row V) (x : Step p) : Fin 8 :=
  Fin.castLE (show Fintype.card (Step p) ≤ 8 by simpa [Step,Fintype.card_sigma] using p.budget)
    (orderedIndex (Step p) x)

def Row.axis (p : Row V) (x : Step p) : Axis := Fin.natAdd 3 (p.number x)

def Row.out (p : Row V) (a : Fin p.terms) := p.axis (p.last a)

def Row.prev (p : Row V) (x : Step p) : Option (Step p) :=
  if h : x.2.val+1 < (p.word x.1).length then some ⟨x.1,⟨x.2.val+1,h⟩⟩ else none

def Row.rooted (p : Row V) : Option (Step p) → Axis
  | none => 0
  | some x => p.axis x

def Row.before (p : Row V) (x : Step p) := p.rooted (p.prev x)

def Row.path (p : Row V) : Finset Axis := Finset.univ.image p.rooted

def Row.ends (p : Row V) : Finset Axis := Finset.univ.image p.out

end BoundaryDomains.Compiler
