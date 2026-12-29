import Theoretical.Inverse.Forms.FormBasis

/-! # Isometry between two Hermitian spaces at the rank cost of the defect -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Module
open scoped Matrix ComplexOrder

variable {d k m n r : ℕ} {F : Coeff} {A B X : Square d} {u v : Fin d → ℂ} {a : ℂ}

theorem coordinate_completion {U V : Square d} (ha : Uᴴ*U = A) (hb : Vᴴ*V = B)
    (hu : IsUnit U.det) (hv : IsUnit V.det)
    (hfu : ∀ i j, F.admits (U i j)) (hfv : ∀ i j, F.admits (V i j))
    (hfx : ∀ i j, F.admits (X i j)) :
    ∃ Y : Square d, (∀ i j, F.admits (Y i j)) ∧ IsUnit Y ∧ Yᴴ * B * Y = A ∧
      (Y-X).rank ≤ (Xᴴ * B * X - A).rank := by
  let Z := V * X * U⁻¹
  have hfZ : ∀ i j, F.admits (Z i j) :=
    Coeff.product (Coeff.product hfv hfx) (Coeff.nonsingular hfu)
  obtain ⟨W,hW,hR⟩ := Alignment.polar_rank hfZ
  let Y := V⁻¹ * W.val * U
  have he : Y-X = V⁻¹ * (W.val-Z) * U := by
    unfold Y Z
    rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      nonsing_inv_mul _ hv,Matrix.one_mul,Matrix.mul_assoc X,nonsing_inv_mul _ hu,Matrix.mul_one]
  refine ⟨Y,Coeff.product (Coeff.product (Coeff.nonsingular hfv) hW) hfu,?_,
    push_unitary ha hb hv W,?_⟩
  · have hu' := (isUnit_iff_isUnit_det U).mpr hu
    have hv'' : IsUnit V⁻¹ := ⟨⟨V⁻¹,V,nonsing_inv_mul _ hv,mul_nonsing_inv _ hv⟩,rfl⟩
    exact (hv''.mul (show IsUnit W.val from
      ⟨⟨W.val,star W.val,W.property.2,W.property.1⟩,rfl⟩)).mul hu'
  · rw [he]
    have hz : Zᴴ * Z - 1 = (U⁻¹)ᴴ * (Xᴴ * B * X - A) * U⁻¹ := pullback_error ha hb hu
    rw [hz] at hR
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
      (hR.trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))))

theorem completion (ha : A.PosDef) (hb : B.PosDef) (hfa : ∀ i j, F.admits (A i j))
    (hfb : ∀ i j, F.admits (B i j)) (hfx : ∀ i j, F.admits (X i j)) :
    let k := copies F
    ∃ Y : Square (d*k), (∀ i j, F.admits (Y i j)) ∧ IsUnit Y ∧
      Yᴴ * repeatMap k B * Y = repeatMap k A ∧
      (Y-repeatMap k X).rank ≤ k * (Xᴴ * B * X - A).rank := by
  obtain ⟨U,hU,hu,h₁⟩ := full_form ha hfa
  obtain ⟨V,hV,hv,h₂⟩ := full_form hb hfb
  obtain ⟨Y,hY,hy,he,hR⟩ :=
    coordinate_completion h₁ h₂ hu hv hU hV (repeat_field (copies F) hfx)
  refine ⟨Y,hY,hy,he,?_⟩
  rw [← repeat_star,← repeat_mul,← repeat_mul,repeat_eq _ (Xᴴ * B * X),repeat_eq (copies F) A,
    ← map_sub,← repeat_eq,repeat_rank,Nat.mul_comm (Xᴴ * B * X - A).rank (copies F)] at hR
  exact hR

end BoundaryDomains.Factor
