import Statement.Foundations.Dedicated.ActiveSlot

/-! # The full finite-dimensional game and its dedicated-slot strategy -/

noncomputable section
namespace BoundaryDomains.Diagonal

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Bounds
open scoped Matrix

variable {V : Type} [Fintype V] {a b k : ℕ} {P : Table V a}
variable {E : V → V → Prop}

/-- Each outcome acts by a matrix on one side of a bipartite state. -/
abbrev Local (V : Type) (k d : ℕ) := V ⊕ Fin k → Option V → Square d

def weight (R : Block ℂ a b) (M : Square a) (N : Square b) : ℝ :=
  energy (M * R * Nᵀ) / energy R

/-- Diagonal wins, and off-diagonal wins after subtracting all forbidden
active pairs. The inactive symbol contributes to neither sum. -/
def expected (E : V → V → Prop) (R : Block ℂ a b) (M : Local V k a) (N : Local V k b)
    (x y : V ⊕ Fin k) : ℝ :=
  if x = y then ∑ v, weight R (M x (some v)) (N y (some v))
  else 1 - ∑ u, ∑ v, if u = v ∨ E u v ∨ E v u then
    weight R (M x (some u)) (N y (some v)) else 0

def average (E : V → V → Prop) (R : Block ℂ a b) (M : Local V k a) (N : Local V k b) : ℝ :=
  (∑ x, ∑ y, expected E R M N x y) / (Fintype.card (V ⊕ Fin k):ℝ)^2

/-- The two local orders are independent. The normalization in weight allows
any nonzero coefficient matrix for the state. -/
def entangledScores (E : V → V → Prop) (k : ℕ) : Set ℝ :=
  {p | ∃ a b : ℕ, ∃ R : Block ℂ a b, R ≠ 0 ∧ ∃ M : Local V k a, ∃ N : Local V k b,
    (∀ x, ∑ u, (M x u)ᴴ * M x u = 1) ∧ (∀ y, ∑ v, (N y v)ᴴ * N y v = 1) ∧
      average E R M N = p}

def select (P : Table V a) : Local V k a
  | .inl u, none => 1 - P u
  | .inl u, some v => if v = u then P u else 0
  | .inr _, none => 1
  | .inr _, some _ => 0

end BoundaryDomains.Diagonal
