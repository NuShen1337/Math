import Theoretical.Foundations.Quartic.CirclePair
import Theoretical.Foundations.RankObstruction.RankCharge

/-! # A trace-changing automorphism that fixes both rational coefficient fields -/

noncomputable section
namespace BoundaryDomains.RankCost

open Complex Polynomial
open scoped Classical ComplexConjugate

theorem fix_imaginary :
    ∃ σ : ℂ ≃+* ℂ, σ smallTrace = largeTrace ∧ σ I = I := by
  obtain ⟨σ,hs⟩ := trace_change
  have hh : σ I ^ 2 = I ^ 2 := by rw [← map_pow,I_sq,map_neg,map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with he|he
  · exact ⟨σ,hs,he⟩
  refine ⟨σ.trans (starRingAut : ℂ ≃+* ℂ),?_,?_⟩
  · change conj (σ smallTrace) = largeTrace
    rw [hs]
    unfold largeTrace
    rw [show (2:ℂ) = 1+1 by norm_num,map_div₀,map_add,map_add,map_one,conj_ofReal]
  · change conj (σ I) = I
    rw [he,map_neg,conj_I,neg_neg]

theorem fixed_entry {F : Coeff} (hf : F = .rational ∨ F = .gaussian)
    {σ : ℂ ≃+* ℂ} (hs : σ I = I) {x : ℂ} (hx : F.admits x) : σ x = x := by
  rcases hf with rfl|rfl
  · obtain ⟨q,rfl⟩ := hx
    rw [map_ratCast]
  · obtain ⟨a,b,rfl⟩ := hx
    rw [map_add,map_mul,hs,map_ratCast,map_ratCast]

theorem fixed_matrix {F : Coeff} (hf : F = .rational ∨ F = .gaussian)
    {σ : ℂ ≃+* ℂ} (hs : σ I = I) {d : ℕ} {Z : Sq d} (hz : ∀ i j, F.admits (Z i j)) :
    σ.toRingHom.mapMatrix Z = Z := by
  ext i j
  exact fixed_entry hf hs (hz i j)

theorem full_quartic {F : Coeff} (hf : F = .rational ∨ F = .gaussian)
    {d : ℕ} [NeZero d] {Z : Sq d} (hu : Z ∈ unitary (Sq d)) (hz : ∀ i j, F.admits (Z i j)) :
    (quartic Z).rank = d := by
  obtain ⟨σ,ht,hs⟩ := fix_imaginary
  obtain ⟨r,hr,h⟩ := expanding_root
  have hn : r ≠ 0 := fun he => by rw [he,norm_zero] at hr;linarith
  obtain ⟨h₁,h₂⟩ := real_shifts_unit hu (show 1 < ‖r‖ by linarith)
  rw [rank_of_unitary_quartic hu,← coeff_rank σ,conjugate_quadratic σ ht,
    fixed_matrix hf hs hz,factor_real hn h,Matrix.rank_of_isUnit _ (h₁.mul h₂),Fintype.card_fin]

end BoundaryDomains.RankCost
