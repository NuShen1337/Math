import Statement.Inverse.CommonKernel.JointLayout
import Statement.Inverse.TerminalValues.TerminalDesign

/-! # One terminal of weight equal to the number of axes -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

abbrev Port (L : J → Expr V) := OpenName (Location L) (Wire L) (Probe L)

def idle (L : J → Expr V) (i : Fin 3) : Port L := .inl (.inl i)

def edge (t : Step L) : Port L := .inr (.inl (path t,true))

def equation (L : J → Expr V) (j : J) : Port L := .inr (.inr (.inr (.inr j)))

variable [Fintype J]

def neighbors (L : J → Expr V) : Finset (Port L) :=
  Finset.univ.image (idle L) ∪ Finset.univ.image (edge (L:=L)) ∪
    Finset.univ.image (equation L)

def terminal (L : J → Expr V) : Terminals (Location L) (Wire L) (Probe L) Unit where
  graph := ⊥
  neighbors := fun _ => neighbors L
  weights := fun _ => Fintype.card (Location L)
  positive := fun _ => Fintype.card_pos

end BoundaryDomains.Common
