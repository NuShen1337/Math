import Theoretical.Bounds.Inertia.NonpositiveSide

/-! # The positive inertia cannot exceed the rank of the positive summand -/

noncomputable section
namespace BoundaryDomains.Bounds.Inertia

open Module LinearMap
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {X Y Z : Type}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
variable {p : ℝ} {T : X →ₗ[ℝ] Z} {U : Y →ₗ[ℝ] Z} {H : Z →ₗ[ℝ] Z}


theorem zero_component (hh : H.IsSymmetric) {y : Z} {a : ℝ}
    (he : H y = a • y) (ha : a ≤ 0) {z : Z} (hz : z ∈ positive H) :
    inner ℝ z y = 0 := by
  refine Submodule.span_induction (p:=fun x _ => inner ℝ x y = 0) ?_ ?_ ?_ ?_ hz
  · rintro x ⟨b,hb,hx⟩
    have h := hh x y
    rw [hx,he,real_inner_smul_left,real_inner_smul_right] at h
    exact (mul_eq_mul_right_iff.mp h).resolve_left (ne_of_gt (ha.trans_lt hb))
  · exact inner_zero_left _
  · intro x y' _ _ hx hy
    rw [inner_add_left,hx,hy,add_zero]
  · intro c x _ hx
    rw [real_inner_smul_left,hx,mul_zero]

variable [FiniteDimensional ℝ Z]

theorem on_positive (hh : H.IsSymmetric) {z : Z} (hz : z ∈ positive H) (hn : z ≠ 0) :
    0 < inner ℝ (H z) z := by
  let b := hh.eigenvectorBasis (n:=finrank ℝ Z) rfl
  let a := hh.eigenvalues (n:=finrank ℝ Z) rfl
  have he (i) : H (b i) = a i • b i := hh.apply_eigenvectorBasis rfl i
  have hf (i) : inner ℝ (H z) (b i) * inner ℝ (b i) z = a i * (inner ℝ z (b i))^2 := by
    rw [hh z (b i),he,real_inner_smul_right,real_inner_comm (b i) z]
    ring
  have hi : ∃ i, inner ℝ z (b i) ≠ 0 := by
    by_contra! h
    have hd := b.sum_inner_mul_inner z z
    simp [h] at hd
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)).ne hd
  rw [← b.sum_inner_mul_inner (H z) z]
  simp only [hf]
  refine Finset.sum_pos' (fun i _ => ?_) ?_
  · by_cases hp : 0 < a i
    · exact mul_nonneg hp.le (sq_nonneg _)
    rw [zero_component hh (he i) (not_lt.mp hp) hz]
    simp
  · obtain ⟨i,hi⟩ := hi
    have hp : 0 < a i := lt_of_not_ge fun ha => hi (zero_component hh (he i) ha hz)
    exact ⟨i,Finset.mem_univ _,mul_pos hp (sq_pos_of_ne_zero hi)⟩

theorem index_range (T : X →ₗ[ℝ] Z) (U : Y →ₗ[ℝ] Z) (p : ℝ) :
    positiveIndex (difference T U p) ≤ finrank ℝ (range U) := by
  let K := positive (difference T U p)
  have hj : K ⊓ (range U)ᗮ = ⊥ := by
    refine eq_bot_iff.mpr fun z hz => ?_
    change z = 0
    by_contra hn
    have he := on_positive (symmetric_difference T U p) hz.1 hn
    have h₀ := (Submodule.mem_orthogonal _ _).mp hz.2 (U (adjoint U z)) ⟨_,rfl⟩
    simp only [difference,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,
      inner_sub_left,real_inner_smul_left,h₀] at he
    rw [← adjoint_inner_right T,real_inner_self_eq_norm_sq] at he
    exact he.not_ge (sub_nonpos.mpr (by positivity))
  have hf := Submodule.finrank_sup_add_finrank_inf_eq K (range U)ᗮ
  rw [hj,finrank_bot,add_zero] at hf
  have ht := (K ⊔ (range U)ᗮ).finrank_le
  have ho := (range U).finrank_add_finrank_orthogonal
  change finrank ℝ K ≤ _
  omega

end BoundaryDomains.Bounds.Inertia
