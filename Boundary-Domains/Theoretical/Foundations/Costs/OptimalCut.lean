import Theoretical.Foundations.Costs.Spectral
import Theoretical.Foundations.Costs.RankComparison

/-! # Exact singular counts as minimum ranks of corrections in operator norm -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {A B : Square d} {z : ℝ}

/-- Inverting only on the singular directions strictly above z leaves a
strict margin for every perturbation of norm at most z. -/
theorem threshold_inverse (T : Square d) (s : Fin d → ℝ)
    (hT : Tᴴ*T = diagonal fun i => (s i : ℂ)) (hz : 0 ≤ z) :
    ∃ L : Square d, ‖L‖*z < 1 ∧ IsProjection (L*T) ∧
      (L*T).rank = (Finset.univ.filter fun i => z^2 < s i).card := by
  let f : Fin d → ℂ := fun i => if z^2 < s i then 1 else 0
  let g : Fin d → ℂ := fun i => if z^2 < s i then (s i : ℂ)⁻¹ else 0
  let D := diagonal g
  have hd : Dᴴ = D := by
    unfold D
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : z^2 < s i <;> simp [g,hi]
  have hg : ∀ i, z^2 < s i → (s i : ℂ) ≠ 0 := by
    intro i hi
    exact_mod_cast ((sq_nonneg z).trans_lt hi).ne'
  have hinv : D*Tᴴ*T = diagonal f := by
    rw [Matrix.mul_assoc,hT]
    unfold D
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : z^2 < s i
    · simp [g,f,h,hg i h]
    · simp [g,f,h]
  have hp : IsProjection (diagonal f) := by
    constructor
    · rw [diagonal_conjTranspose]
      congr 1
      funext i
      simp [f]
    · rw [diagonal_mul_diagonal]
      congr 1
      funext i
      simp [f]
  refine ⟨D*Tᴴ,?_,hinv.symm ▸ hp,?_⟩
  · by_cases h0 : z = 0
    · simp [h0]
    have he : (D*Tᴴ)*(D*Tᴴ)ᴴ = diagonal g := by
      rw [conjTranspose_mul,hd,conjTranspose_conjTranspose,← Matrix.mul_assoc,hinv]
      unfold D
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : z^2 < s i <;> simp [f,g,hi]
    have hns : ‖D*Tᴴ‖^2 = ‖g‖ := by
      have hh := l2_opNorm_conjTranspose_mul_self (D*Tᴴ)ᴴ
      rw [conjTranspose_conjTranspose,l2_opNorm_conjTranspose,he,l2_opNorm_diagonal] at hh
      exact (sq _).trans hh.symm
    have hz' : 0 < z^2 := by positivity
    have hgn : ‖g‖ < 1/z^2 := by
      apply (pi_norm_lt_iff (by positivity : 0 < 1/z^2)).mpr
      intro i
      unfold g
      split
      · rename_i h
        rw [norm_inv,Complex.norm_real, Real.norm_eq_abs,abs_of_pos (hz'.trans h),one_div]
        simpa only [one_div] using one_div_lt_one_div_of_lt hz' h
      · rw [norm_zero]
        positivity
    have hlt : (‖D*Tᴴ‖*z)^2 < 1 := by
      rw [mul_pow,hns]
      exact (lt_div_iff₀ hz').mp hgn
    nlinarith
  · rw [hinv]
    have ht := hp.trace_eq_rank
    rw [trace_diagonal] at ht
    simp only [f,← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,mul_one] at ht
    exact Nat.cast_injective (R := ℂ) ht.symm

theorem badCount_le_rank (h : ‖A-B‖ ≤ z) :
    badCount A z ≤ B.rank := by
  obtain ⟨U,hu⟩ := diagonalized A
  obtain ⟨L,hl,hp,hr⟩ := threshold_inverse _ _ hu ((norm_nonneg _).trans h)
  have hs : ‖L * (A * U.val) - L * (B * U.val)‖ < 1 := by
    rw [← Matrix.mul_sub, ← Matrix.sub_mul]
    apply (norm_mul_le _ _).trans_lt
    rw [CStarRing.norm_mul_coe_unitary]
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_lt hl
  rw [badCount, ← hr]
  exact (hp.rank_of_close hs).trans
    ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _))

theorem best_correction (A : Square d) (hz : 0 ≤ z) :
    IsLeast {r | ∃ B : Square d, ‖A-B‖ ≤ z ∧ B.rank = r} (badCount A z) := by
  constructor
  · obtain ⟨B,hb,hr⟩ := spectral_cut A hz
    exact ⟨B,hb,le_antisymm hr (badCount_le_rank hb)⟩
  · rintro _ ⟨B,hB,rfl⟩
    exact badCount_le_rank hB

theorem badCount_at_zero (A : Square d) : badCount A 0 = A.rank := by
  obtain ⟨B,hb,hr⟩ := (best_correction A (le_refl 0)).1
  rw [← sub_eq_zero.mp (norm_le_zero_iff.mp hb)] at hr
  exact hr.symm

end BoundaryDomains
