import Statement.Foundations.Alternation.GameTable

/-! # Singleton and edge contexts for the oracular convention -/

noncomputable section
namespace BoundaryDomains.Oracular

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
variable {d : ℕ} {F : Coeff} {P : Table (V × W) d}

/-- One orientation per undirected input edge. -/
abbrev Link (G : SimpleGraph V) :=
  {p : V × V // G.Adj p.1 p.2 ∧ Fintype.equivFin V p.1 < Fintype.equivFin V p.2}

abbrev Answer (H : SimpleGraph W) := {p : W × W // H.Adj p.1 p.2}

abbrev Cell (G : SimpleGraph V) (H : SimpleGraph W) := (V × W) ⊕ (Link G × Answer H)

def point : Cell G H → Bool → V × W
  | .inl a, _ => a
  | .inr (e,a), false => (e.val.1,a.val.1)
  | .inr (e,a), true => (e.val.2,a.val.2)

def graph (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (Cell G H) where
  Adj a b := ∃ i j, (point a i).1 = (point b j).1 ∧ (point a i).2 ≠ (point b j).2
  symm := by
    constructor
    rintro _ _ ⟨i,j,h,k⟩
    exact ⟨j,i,h.symm,k.symm⟩
  loopless := by
    constructor
    rintro (x|⟨e,a⟩) ⟨i,j,h,k⟩
    · exact k rfl
    · cases i <;> cases j
      · exact k rfl
      · exact e.property.1.ne h
      · exact e.property.1.ne h.symm
      · exact k rfl

def count (G : SimpleGraph V) := Fintype.card V + Fintype.card (Link G)

def singles (Q : Table (Cell G H) d) : Table (V × W) d := fun p => Q (.inl p)

def joint (Q : Table (Cell G H) d) (e : Link G) : Table (Answer H) d :=
  fun a => Q (.inr (e,a))

def extend (G : SimpleGraph V) (H : SimpleGraph W) (P : Table (V × W) d) :
    Table (Cell G H) d := fun c => P (point c false) * P (point c true)

structure Map (F : Coeff) (G : SimpleGraph V) (H : SimpleGraph W) (P : Table (V × W) d)
    : Prop extends Flips.QuantumMap F G H P where
  commute : ∀ x x', G.Adj x x' → ∀ y z, Commute (P (x,y)) (P (x',z))

end BoundaryDomains.Oracular
