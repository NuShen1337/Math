import Statement.Inverse.TerminalValues.ControlEdges
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # Weighted terminals may meet all exposed labels and one another -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L H : Type} {F G : I → R} {b : ℝ}
variable {f : Frame I J} {M N : J → R} {Y : J → Bool → R} {v : I → R}
variable [Fintype I] {C : Layout I J S L} {X : Control I J S L → R}

structure Terminals (I J S V : Type) where
  graph : SimpleGraph V
  neighbors : V → Finset (OpenName I J S)
  weights : V → ℕ
  positive : ∀ v, 0 < weights v

abbrev Node (I J S L V : Type) := Control I J S L ⊕ V

def Terminals.contactsOK (A : Terminals I J S V) (C : Layout I J S L)
    (X : Control I J S L → R) (Z : V → R) : Prop :=
  ∀ v, ∀ u ∈ A.neighbors v, X (C.exposed u) * Z v=0

def Terminals.relation (A : Terminals I J S V) (C : Layout I J S L) :
    Node I J S L V → Node I J S L V → Prop
  | .inl u,.inl v => C.edge u v
  | .inr i,.inr j => A.graph.Adj i j
  | .inl u,.inr i => ∃ v ∈ A.neighbors i, u=C.exposed v
  | .inr _,.inl _ => False

def Terminals.fee [Fintype V] (A : Terminals I J S V) (Z : V → ℝ) : ℝ :=
  ∑ i, A.weights i * Z i

def Terminals.bill [Fintype V] (A : Terminals I J S V) : ℕ :=
  ∑ i, A.weights i * (A.neighbors i).card

end BoundaryDomains.Free
