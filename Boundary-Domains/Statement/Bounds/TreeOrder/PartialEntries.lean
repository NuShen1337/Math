import Statement.Bounds.GramTree.BagCompletion
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # Partial Gram data and the ranks of their completions -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix
variable {α ι : Type}

/-- The data specify only the entries indexed by E. -/
def testedRows (F : Coeff) (E : ι → ι → Prop) (A : Matrix ι ι ℂ) : Set ℕ :=
  {d | ∃ Z : Matrix (Fin d) ι ℂ, Entries F Z ∧ ∀ i j, E i j → (Zᴴ * Z) i j = A i j}

/-- Each height comes from one compatible choice of all the untested entries. -/
def completionHeights [Fintype α] (F : Coeff) (T : SimpleGraph α)
    (s : α → Finset ι) (E : ι → ι → Prop) (A : Matrix ι ι ℂ) : Set ℕ :=
  {h | ∃ M : α → Matrix ι ι ℂ,
    (∀ v, Entries F (principal (s v) (M v))) ∧
    (∀ v, (principal (s v) (M v)).PosSemidef) ∧
    (∀ u v, T.Adj u v → ∀ i ∈ s u, i ∈ s v → ∀ j ∈ s u, j ∈ s v → M u i j = M v i j) ∧
    (∀ v, ∀ i ∈ s v, ∀ j ∈ s v, E i j → M v i j = A i j) ∧
    h = univ.sup fun v => (principal (s v) (M v)).rank}

end BoundaryDomains.Bounds.Bag
