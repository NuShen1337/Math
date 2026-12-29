import Paper.Bounds.RankPatterns.TotalSpectrum
import Mathlib.Analysis.Convex.Function

/-! # Support is a finite maximum on the nondominated tuples -/

noncomputable section
namespace BoundaryDomains.Bounds.Patterns

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type} {F : Coeff} {E : V → V → Prop}
  {d n : ℕ} {P Q : Table V d} {A : Square d} {z w : ℝ} {r s : V → ℕ}

variable [Fintype V]

theorem supporting_tuple (F : Coeff) (E : V → V → Prop) (d : ℕ) (hz : 0 ≤ z)
    {a : V → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∃ r, Maximal (fun s => s ∈ feasible F E d z) r ∧
      weighted r a = support F E d z a := by
  obtain ⟨s,hs,he⟩ := support_at F E d hz a
  obtain ⟨r,hle,hmax⟩ := (finite_feasible F E d z).exists_le_maximal hs
  exact ⟨r,hmax,le_antisymm (support_bounds a hmax.1) (he.trans_le (weighted_mono ha hle))⟩

theorem finite_maximum (F : Coeff) (E : V → V → Prop) (d : ℕ) (hz : 0 ≤ z) :
    ∃ A : Finset (V → ℕ), (∀ r, r ∈ A ↔ Maximal (fun s => s ∈ feasible F E d z) r) ∧
      ∀ a : V → ℝ, (∀ i, 0 ≤ a i) →
        IsGreatest ((fun r => weighted r a) '' (A:Set (V → ℕ))) (support F E d z a) := by
  let M := {r | Maximal (fun s => s ∈ feasible F E d z) r}
  have h : M.Finite := (finite_feasible F E d z).subset (fun _ g => g.1)
  refine ⟨h.toFinset,fun _ => h.mem_toFinset,?_⟩
  intro a ha
  obtain ⟨r,hr,he⟩ := supporting_tuple F E d hz ha
  refine ⟨⟨r,h.mem_toFinset.mpr hr,he⟩,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  exact support_bounds _ (h.mem_toFinset.mp hs).1

theorem convex_support (F : Coeff) (E : V → V → Prop) (d : ℕ) (hz : 0 ≤ z) :
    ConvexOn ℝ Set.univ (support F E d z) := by
  refine ⟨convex_univ,?_⟩
  intro a _ b _ c t hc ht _
  obtain ⟨r,hr,he⟩ := support_at F E d hz (c • a + t • b)
  rw [he,weighted_linear,smul_eq_mul,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (support_bounds a hr) hc)
    (mul_le_mul_of_nonneg_left (support_bounds b hr) ht)

theorem homogeneous_support (F : Coeff) (E : V → V → Prop) (d : ℕ) (hz : 0 ≤ z)
    (a : V → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    support F E d z (c • a) = c * support F E d z a := by
  obtain ⟨r,hr,he⟩ := support_at F E d hz (c • a)
  obtain ⟨s,hs,hg⟩ := support_at F E d hz a
  apply le_antisymm
  · rw [he,weighted_scale]
    exact mul_le_mul_of_nonneg_left (support_bounds _ hr) hc
  · rw [hg,← weighted_scale]
    exact support_bounds _ hs

theorem all_ones (F : Coeff) (E : V → V → Prop) (d : ℕ) (hz : 0 ≤ z) :
    support F E d z (fun _ => 1) = (peakRank F E z d:ℝ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨r,⟨P,hP,hp⟩,he⟩ := support_at F E d hz (fun _ => 1)
    rw [he,← funext hp,weighted_total]
    exact_mod_cast hP.le_peakRank
  · obtain ⟨P,hP,hp⟩ := peakRank_attained F E d hz
    rw [← hp,← weighted_total]
    exact support_bounds _ ⟨P,hP,fun _ => rfl⟩

end BoundaryDomains.Bounds.Patterns
