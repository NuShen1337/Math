import Paper.Inverse.Realization.FormCompletion

/-! # Lemma 24.1 in the original Hermitian coordinates -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Module
open scoped Matrix ComplexOrder

variable {d : ℕ} {F : Coeff} {A B X : Square d}

theorem adjoint_defect (ha : A.PosDef) (B X : Square d) :
    (Xᴴ*B*X - A).rank = ((A⁻¹ * Xᴴ * B) * X - 1).rank := by
  have hu := (isUnit_iff_isUnit_det _).mp ha.isUnit
  conv_rhs => rw [← rank_mul_eq_right_of_isUnit_det _ _ hu]
  rw [Matrix.mul_sub,Matrix.mul_one,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,mul_nonsing_inv _ hu,Matrix.one_mul]

theorem completion_original (ha : A.PosDef) (hb : B.PosDef)
    (hf : ∀ i j, F.admits (A i j)) (hg : ∀ i j, F.admits (B i j))
    (hx : ∀ i j, F.admits (X i j)) :
    let a := copies F
    (∃ J : Square (d*a), (∀ i j, F.admits (J i j)) ∧ IsUnit J ∧
        Jᴴ * J = repeatMap a A) ∧
    ∃ Y : Square (d*a), (∀ i j, F.admits (Y i j)) ∧ IsUnit Y ∧
      Yᴴ * repeatMap a B * Y = repeatMap a A ∧
      (Y - repeatMap a X).rank ≤ a * ((A⁻¹ * Xᴴ * B) * X - 1).rank := by
  obtain ⟨J,hJ,hu,he⟩ := full_form ha hf
  refine ⟨⟨J,hJ,(isUnit_iff_isUnit_det J).mpr hu,he⟩,?_⟩
  rw [← adjoint_defect ha]
  exact completion ha hb hf hg hx

end BoundaryDomains.Factor
