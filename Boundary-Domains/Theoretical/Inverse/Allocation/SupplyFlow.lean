import Statement.Inverse.GraphMinimum.FiberRelation

/-! # Removing one dimension from the total capacity of a family -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem remove_one [Fintype V] (f : V → ℕ) (h : 0 < ∑ v, f v) :
    ∃ (a : V) (g : V → ℕ), ∀ v, f v = g v + if v=a then 1 else 0 := by
  have hv : ∃ a, 0 < f a := by
    by_contra! he
    have hh := sum_eq_zero (s:=univ) (f:=f) fun v _ => Nat.eq_zero_of_le_zero (he v)
    omega
  obtain ⟨a,ha⟩ := hv
  refine ⟨a,fun v => if v=a then f v-1 else f v,fun v => ?_⟩
  dsimp only
  split
  · subst v
    omega
  · omega

theorem capacity_step [Fintype V] (f : V → ℕ) (h : n+1 ≤ ∑ v, f v) :
    ∃ (a : V) (g : V → ℕ), n ≤ (∑ v, g v) ∧
      ∀ v, f v = g v + if v=a then 1 else 0 := by
  obtain ⟨a,g,he⟩ := remove_one f (by omega)
  have ht : (∑ v, f v) = (∑ v, g v) + 1 := by simp [he,Finset.sum_add_distrib]
  exact ⟨a,g,by omega,he⟩

end BoundaryDomains.Minimum
