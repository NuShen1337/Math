import Theoretical.Bounds.Density.ColumnStep

/-! # Density of the principal congruence subgroup in the special orthogonal group -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

theorem orthogonal_approximation (hp : p.Prime) (hm : 0 < m) (hs : 5 ≤ s)
    (ha : rotation A) : A ∈ closure (level p m s) := by
  let i : Fin s := ⟨0,by omega⟩
  rcases extend_columns hp hm hs i univ ha.1 (by simp) with h|h
  · exact h
  have hh := (closed_rotation h).2
  rw [det_mul,axis_det,ha.2] at hh
  norm_num at hh

end BoundaryDomains.Bounds.Congruence
