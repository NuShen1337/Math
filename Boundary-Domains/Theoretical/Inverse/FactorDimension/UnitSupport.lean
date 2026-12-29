import Theoretical.Inverse.FactorDimension.UnitBlock

/-! # Comparison and spectral cuts in the factor itself -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

open RankRing

variable {τ : R → ℂ}

theorem single_compare (h : Comparable τ) (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (ht : (τ P).re ≤ (τ Q).re) : ∃ U, star U * U = P ∧ Q*U=U := by
  obtain ⟨U,hu,hv⟩ := h Unit Unit _ _ (single_proj.mpr hp) (single_proj.mpr hq)
    (by rwa [single_trace,single_trace])
  rw [as_block U,single_adj,single_mul,single_injective.eq_iff] at hu
  rw [as_block U,single_mul,single_injective.eq_iff] at hv
  exact ⟨_,hu,hv⟩

theorem single_cuts (h : SupportCuts τ) (X : R) : ∃ P, CutAt τ X P := by
  obtain ⟨P,he,hf⟩ := h Unit Unit (singleBlock X)
  rw [as_block P] at he hf
  obtain ⟨hp,hg,hh⟩ := he
  rw [single_mul,single_injective.eq_iff] at hg
  refine ⟨_,single_proj.mp hp,hg,?_,?_⟩
  · intro Y hy
    have hr := hh (singleBlock Y) (by rw [single_mul,hy,single_zero])
    rwa [single_mul,← single_zero,single_injective.eq_iff] at hr
  · intro ε hε
    obtain ⟨Y,hy,ht⟩ := hf ε hε
    rw [as_block Y,single_mul,single_proj] at hy
    rw [as_block Y,single_mul,single_trace,single_trace] at ht
    exact ⟨_,hy,ht⟩

end BoundaryDomains.Free
