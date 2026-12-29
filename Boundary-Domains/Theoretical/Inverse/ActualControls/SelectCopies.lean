import Theoretical.Inverse.Axes.Representatives

/-! # Maximal representatives can be taken from the actual copies -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m : ℕ} {V W J : Type} {F : Coeff} {z : ℝ}

theorem vanishes {X : Square d} (h : X.rank=0) : X=0 := by
  rw [Matrix.rank,← Matrix.toLin'_apply',Submodule.finrank_eq_zero,LinearMap.range_eq_bot] at h
  exact toLin'.injective (h.trans (map_zero _).symm)

theorem actual_representatives [Fintype W] {E : V → V → Prop} {f : W → V}
    {T : Table W d} (hz : 0 ≤ z) (h : Fits F (byOccurrence E f) z T) :
    ∃ P : Table V d, Fits F E z P ∧
      (∀ w, ∃ i, f i = f w ∧ T i = P (f w) ∧ (T w).rank ≤ (T i).rank) ∧
      score T ≤ score (P ∘ f) := by
  choose P hp he using largest_copy f T
  have ht (w) := he (f w) w rfl
  refine ⟨P,representative_fits hz h hp,?_,?_⟩
  · intro w
    rcases hp (f w) with hh|⟨i,hi,hg⟩
    · have h₀ : (T w).rank=0 := by simpa [hh] using ht w
      exact ⟨w,rfl,(vanishes h₀).trans hh.symm,le_rfl⟩
    · exact ⟨i,hi,hg,hg.symm ▸ ht w⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.sum_le_sum fun w _ => ht w))
    (Nat.cast_nonneg _)

end BoundaryDomains.Compiler
