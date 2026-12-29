import Statement.Foundations.Experiments.CycleData
import Statement.Foundations.Experiments.GameData
import Statement.Bounds.Geometry.Definitions

/-! # The active outcome at a vertex and a permanently inactive spare slot -/

noncomputable section
namespace BoundaryDomains.Dedicated

open Matrix Finset
open scoped Matrix Classical

variable {V : Type} [Fintype V] {d k : ℕ} {P : Table V d}
variable {E : V → V → Prop}

/-- The joint active probability from the vectorized identity with Bob's
transpose measurement. -/
def joint (A B : Square d) : ℝ :=
  Bounds.energy (A * (1:Square d) * (Bᵀ)ᵀ) / Bounds.energy (1:Square d)

def bonus (E : V → V → Prop) (P : Table V d) : V ⊕ Fin k → V ⊕ Fin k → ℝ
  | .inl u, .inl v =>
    if u = v then joint (P u) (P v)
    else if E u v ∨ E v u then -joint (P u) (P v) else 0
  | _,_ => 0

/-- Off the diagonal the default is a win. The bonus removes the conflicts
and restores active agreements on the diagonal. -/
def success (E : V → V → Prop) (P : Table V d) (k : ℕ) : ℝ :=
  (∑ x : V ⊕ Fin k, ∑ y : V ⊕ Fin k,
    (1 - (if x = y then 1 else 0) + bonus E P x y)) /
      (Fintype.card (V ⊕ Fin k) : ℝ)^2

end BoundaryDomains.Dedicated
