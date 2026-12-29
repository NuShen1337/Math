import Theoretical.Inverse.Forms.CommonGram

/-! # Square coordinates for a positive definite form -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Module
open scoped Matrix ComplexOrder

variable {d k m n r : ℕ} {F : Coeff} {A B X : Square d} {u v : Fin d → ℂ} {a : ℂ}

theorem full_form (ha : A.PosDef) (hf : ∀ i j, F.admits (A i j)) :
    let k := copies F
    ∃ Y : Square (d*k), (∀ i j, F.admits (Y i j)) ∧ IsUnit Y.det ∧ Yᴴ*Y = repeatMap k A := by
  have hr : A.rank = d := by rw [rank_of_isUnit _ ha.isUnit,Fintype.card_fin]
  have h := gram_factor ha.posSemidef hf
  dsimp only at h
  rw [hr] at h
  obtain ⟨Y,hY,he⟩ := h
  rw [← repeat_eq] at he
  refine ⟨Y,hY,?_,he⟩
  have hy : Y.rank = d * copies F := by rw [← rank_conjTranspose_mul_self,he,repeat_rank,hr]
  rw [← isUnit_iff_isUnit_det,← mulVec_surjective_iff_isUnit,
    mulVec_surjective_iff_exists_right_inverse]
  exact full_rows hy

theorem pullback_unit (hB : B = Xᴴ*X) (hx : IsUnit X.det) :
    (X⁻¹)ᴴ * B * X⁻¹ = 1 := by
  rw [hB,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_nonsing_inv X hx,
    Matrix.mul_one,← conjTranspose_mul,Matrix.mul_nonsing_inv X hx,conjTranspose_one]

theorem pullback_error {U V : Square d} (ha : Uᴴ*U = A) (hb : Vᴴ*V = B)
    (hu : IsUnit U.det) :
    let Z := V * X * U⁻¹
    Zᴴ*Z - 1 = (U⁻¹)ᴴ * (Xᴴ * B * X - A) * U⁻¹ := by
  have h₁ : (V*X)ᴴ*(V*X) = Xᴴ*B*X := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,hb,Matrix.mul_assoc]
  rw [← h₁,Matrix.mul_sub,Matrix.sub_mul,pullback_unit ha.symm hu]
  dsimp only
  rw [conjTranspose_mul (V*X)]
  simp only [Matrix.mul_assoc]

theorem push_unitary {U V : Square d} (ha : Uᴴ*U = A) (hb : Vᴴ*V = B)
    (hv : IsUnit V.det) (W : unitary (Square d)) :
    let Y := V⁻¹*W.val*U
    Yᴴ*B*Y = A := by
  dsimp only
  rw [conjTranspose_mul,conjTranspose_mul]
  have he := pullback_unit hb.symm hv
  simp only [Matrix.mul_assoc] at he ⊢
  rw [← Matrix.mul_assoc B,← Matrix.mul_assoc (V⁻¹)ᴴ,← Matrix.mul_assoc (V⁻¹)ᴴ]
  rw [Matrix.mul_assoc (V⁻¹)ᴴ B,he,Matrix.one_mul,← Matrix.mul_assoc W.valᴴ,
    ← star_eq_conjTranspose W.val,W.property.1,Matrix.one_mul,ha]

end BoundaryDomains.Factor
