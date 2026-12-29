import Theoretical.Inverse.Separable.ProbeSelection

/-! # Iterating a countable supply of operations -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

theorem levels_countable (W : Witnesses R) (hs : S.Countable) (n : ℕ) :
    (levels W S n).Countable := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [levels,extensionSet]
    exact (((ih.union (ih.image _)).union (ih.image2 ih _)).union (ih.image2 ih _)).union
      (ih.biUnion fun X _ => Set.countable_iUnion fun b => Set.countable_range _)

theorem levels_mono (W : Witnesses R) (S : Set R) : Monotone (levels W S) := by
  apply monotone_nat_of_le_succ
  intro n X h
  rw [levels]
  exact Or.inl (Or.inl (Or.inl (Or.inl h)))

theorem same_level {W : Witnesses R} (hx : X ∈ generated W S) (hy : Y ∈ generated W S) :
    ∃ n, X ∈ levels W S n ∧ Y ∈ levels W S n := by
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hy
  exact ⟨max n m,levels_mono W S (le_max_left n m) hn,
    levels_mono W S (le_max_right n m) hm⟩

end BoundaryDomains.Tracial
