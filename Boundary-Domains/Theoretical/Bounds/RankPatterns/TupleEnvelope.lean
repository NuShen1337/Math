import Theoretical.Bounds.RankPatterns.FinitePatterns

/-! # A finite maximum of rank functionals -/

noncomputable section
namespace BoundaryDomains.Bounds.Patterns

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type} {F : Coeff} {E : V → V → Prop}
  {d n : ℕ} {P Q : Table V d} {A : Square d} {z w : ℝ} {r s : V → ℕ}

variable [Fintype V]

theorem weighted_mono {a : V → ℝ} (ha : ∀ i, 0 ≤ a i) (h : r ≤ s) :
    weighted r a ≤ weighted s a :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h i)) (ha i)

theorem support_bounds (a : V → ℝ) (hr : r ∈ feasible F E d z) :
    weighted r a ≤ support F E d z a :=
  le_csSup ((finite_feasible F E d z).image (fun x => weighted x a)).bddAbove ⟨r,hr,rfl⟩

theorem support_at (F : Coeff) (E : V → V → Prop) (d : ℕ) (hz : 0 ≤ z) (a : V → ℝ) :
    ∃ r ∈ feasible F E d z, support F E d z a = weighted r a := by
  obtain ⟨r,hr,hm⟩ := Set.Finite.exists_maximalFor (fun r => weighted r a)
    (feasible F E d z) (finite_feasible F E d z) (feasible_nonempty F E d hz)
  refine ⟨r,hr,le_antisymm ?_ (support_bounds a hr)⟩
  refine csSup_le ⟨_,r,hr,rfl⟩ ?_
  rintro _ ⟨s,hs,rfl⟩
  exact le_of_not_gt fun h => h.not_ge (hm hs h.le)

theorem weighted_linear (r : V → ℕ) (a b : V → ℝ) (c t : ℝ) :
    weighted r (c • a + t • b) = c * weighted r a + t * weighted r b := by
  unfold weighted
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [smul_eq_mul,add_mul,mul_assoc]

theorem weighted_scale (r : V → ℕ) (a : V → ℝ) (c : ℝ) :
    weighted r (c • a) = c * weighted r a := by
  simpa using weighted_linear r a a c 0

theorem weighted_total (P : Table V d) :
    weighted (fun i => (P i).rank) (fun _ => 1) = (totalRank P:ℝ) := by
  simp [weighted,totalRank]

end BoundaryDomains.Bounds.Patterns
