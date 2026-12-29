import Paper.Bounds.Arithmetic.MaskBound

/-! # A field-preserving correction at the same threshold -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

variable [Fintype V] {Δ : ℕ}

theorem clean_field (E : V → V → Prop) (e : (Σ v, Fin (r v)) ≃ Fin n)
    (hh : ∀ i j, F.admits (H i j)) (hx : F.admits (x:ℂ)) (i j : Fin n) :
    F.admits (clean E e H x i j) := by
  have hm : F.admits (masked E e H i j) := by
    obtain ⟨⟨v,a⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨u,b⟩,rfl⟩ := e.surjective j
    change F.admits (block ℂ e v u (masked E e H) a b)
    rw [masked_at]
    split
    · exact hh _ _
    · exact F.zero
  simp only [clean,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one]
  exact Coeff.mul (Coeff.inv (Coeff.add F.one hx))
    (Coeff.add (hh _ _) (Coeff.sub (Coeff.mul hx (admits_one_matrix F _ _)) hm))

theorem clean_diagonal (hL : ∀ v, ¬E v v) (hi : ∀ v, block ℂ e v v H = 1)
    (hx : 0 ≤ x) (v : V) : block ℂ e v v (clean E e H x) = 1 := by
  rw [clean,map_smul,map_add,hi,map_sub,map_smul,restrict_one,masked_at,
    ite_eq_right (hL v),sub_zero,show 1 + x • (1 : Square (r v)) = (1+x) • (1 : Square (r v)) by rw [add_smul,one_smul],inv_smul_smul₀ (by positivity : (1+x) ≠ 0)]

theorem clean_edges (hL : ∀ v, ¬E v v) (e : (Σ v, Fin (r v)) ≃ Fin n)
    (H : Square n) (x : ℝ) {v u : V} (hvu : E v u) :
    block ℂ e v u (clean E e H x) = 0 := by
  have hv : v ≠ u := by rintro rfl;exact hL _ hvu
  rw [clean,map_smul,map_add,map_sub,map_smul,restrict_off e hv,smul_zero,masked_at,
    ite_eq_left hvu,zero_sub,add_neg_cancel,smul_zero]

theorem clean_high (e : (Σ v, Fin (r v)) ≃ Fin n)
    (hs : ∀ u v, E u v → E v u) (hd : ∀ u, degree E u ≤ Δ)
    (hh : H.PosSemidef) (hw : 0 ≤ w) (ht : (1+(Δ:ℝ)*w)⁻¹ * (2*(Δ:ℝ)*w) ≤ t)
    (h : ∀ v u, E v u → ‖block ℂ e v u H‖ ≤ w) :
    ∃ h' : (clean E e H ((Δ:ℝ)*w)).PosSemidef, above h' t ≤ H.rank := by
  let x := (Δ:ℝ)*w
  have hx : 0 ≤ x := by unfold x;positivity
  obtain ⟨hp,he⟩ := mask_shift e hs hd hh.isHermitian hw h
  have ht' : (clean E e H x).PosSemidef :=
    (smul_nonneg (show 0 ≤ (1+x)⁻¹ by positivity) (add_nonneg hh.nonneg hp)).posSemidef
  refine ⟨ht',(high_rank ht' (B := (1+x)⁻¹ • H) ?_).trans ?_⟩
  · rw [clean,← smul_sub,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (1+x)⁻¹)).trans ht
  · have heq : (1+x)⁻¹ • H = ((1+x)⁻¹ • (1 : Square n))*H := by
      rw [Matrix.smul_mul,Matrix.one_mul]
    rw [heq]
    exact rank_mul_le_right _ _

end BoundaryDomains.Bounds.Spectral
