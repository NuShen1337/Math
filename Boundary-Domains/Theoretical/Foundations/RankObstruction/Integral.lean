import Theoretical.Foundations.Costs.Spectral
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Integral characteristic polynomials and denominator costs

A common denominator is supplied by a witness that clears every entry.
It need not be the smallest possible denominator.
-/

noncomputable section
namespace BoundaryDomains

open Matrix Polynomial
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder

variable {d : ℕ} {A P T : Square d} {b c : ℕ}

theorem gaussian_integer_norm (a : GaussianInt) (ha : GaussianInt.toComplex a ≠ 0) :
    1 ≤ ‖GaussianInt.toComplex a‖ := by
  have hne : a ≠ 0 := fun h => ha (h ▸ map_zero _)
  have h₁ : (1:ℤ) ≤ a.norm := (GaussianInt.norm_pos.mpr hne)
  have h₂ : (1:ℝ) ≤ (a.norm:ℝ) := by exact_mod_cast h₁
  rw [GaussianInt.intCast_real_norm,Complex.normSq_eq_norm_sq] at h₂
  change 1 ≤ ‖(a:ℂ)‖
  nlinarith [norm_nonneg (a:ℂ)]

/-- Removing all zero eigenvalues leaves the first nonzero coefficient,
up to its sign. -/
theorem positive_eigenvalue_product (h : A.PosSemidef) :
    ∃ j, ‖A.charpoly.coeff j‖ =
      ∏ i ∈ Finset.univ.filter (fun i => h.1.eigenvalues i ≠ 0), h.1.eigenvalues i := by
  let e := h.1.eigenvalues
  let S := Finset.univ.filter fun i => e i ≠ 0
  let T := Finset.univ.filter fun i => ¬ e i ≠ 0
  let f := fun i => X - C (e i : ℂ)
  have ht : ∏ i ∈ T, f i = X^T.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    have he : e i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
    simp [f,he]
  have he : A.charpoly = (∏ i ∈ S, f i) * X^T.card := by
    rw [h.1.charpoly_eq,← ht]
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => e i ≠ 0) f).symm
  refine ⟨0+T.card,?_⟩
  rw [he,coeff_mul_X_pow,coeff_zero_eq_eval_zero,eval_prod,norm_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [f,e,Real.norm_eq_abs,abs_of_nonneg (h.eigenvalues_nonneg i)]

theorem psd_trace_rank (h : A.PosSemidef)
    (hc : ∀ j, A.charpoly.coeff j ≠ 0 → 1 ≤ ‖A.charpoly.coeff j‖) :
    (A.rank:ℝ) ≤ A.trace.re := by
  let e := h.1.eigenvalues
  let S := Finset.univ.filter fun i => e i ≠ 0
  have hp (i) (hi : i ∈ S) : 0 < e i :=
    lt_of_le_of_ne (h.eigenvalues_nonneg i) (Ne.symm (Finset.mem_filter.mp hi).2)
  obtain ⟨j,hj⟩ := positive_eigenvalue_product h
  have hpos : 0 < ‖A.charpoly.coeff j‖ := hj.symm ▸ Finset.prod_pos hp
  have hprod : 1 ≤ ∏ i ∈ S, e i := (hc j (norm_pos_iff.mp hpos)).trans_eq hj
  have hlog := Real.log_nonneg hprod
  rw [Real.log_prod (fun i hi => (hp i hi).ne')] at hlog
  have ht : 0 ≤ ∑ i ∈ S, (e i - 1) :=
    hlog.trans (Finset.sum_le_sum fun i hi => Real.log_le_sub_one_of_pos (hp i hi))
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at ht
  have hs : ∑ i ∈ S, e i = A.trace.re := by
    rw [h.1.trace_eq_sum_eigenvalues]
    simp [S,e,Finset.sum_filter_ne_zero]
  have hr : A.rank = S.card := by rw [h.1.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  rw [hr,← hs]
  exact sub_nonneg.mp ht

theorem psd_trace_le_rank_norm (h : A.PosSemidef) :
    A.trace.re ≤ (A.rank:ℝ) * ‖A‖ := by
  cases isEmpty_or_nonempty (Fin d) with
  | inl hempty =>
    have he : A = 0 := by ext i; exact isEmptyElim i
    simp [he]
  | inr hne =>
    let e := h.1.eigenvalues
    let S := Finset.univ.filter fun i => e i ≠ 0
    have hs : ∑ i ∈ S, e i = A.trace.re := by
      rw [h.1.trace_eq_sum_eigenvalues]
      simp [S,e,Finset.sum_filter_ne_zero]
    have hr : A.rank = S.card := by rw [h.1.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
    rw [hr,← hs,← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i _
    have h₁ := spectrum.norm_le_norm_of_mem (h.1.eigenvalues_mem_spectrum_real i)
    rw [Real.norm_eq_abs,abs_of_nonneg (h.eigenvalues_nonneg i)] at h₁
    exact h₁

theorem positive_rank_of_ne_zero (ha : A ≠ 0) : 0 < A.rank := by
  apply Nat.pos_of_ne_zero
  intro h
  apply ha
  rw [Matrix.rank,← Matrix.toLin'_apply',Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot] at h
  exact toLin'.injective (h.trans (map_zero _).symm)

/-- For rational and Gaussian rational projections, the input matrix Z
clears the product. The product itself need not be self-adjoint. -/
theorem integral_product (hp : IsProjection P) (ht : IsProjection T) (hb : 0 < b)
    (Z : Block GaussianInt d d) (hz : Z.map GaussianInt.toComplex = (b:ℂ) • (P*T)) :
    ((P*T).rank:ℝ) ≤ (b:ℝ)*(P*T).trace.re ∧
    (P*T ≠ 0 → 1 ≤ (b:ℝ)*‖P*T‖^2) := by
  let H := (b:ℂ) • ((P*T)ᴴ * (P*T))
  have hps : H.PosSemidef :=
    (posSemidef_conjTranspose_mul_self _).smul (show 0 ≤ (b:ℂ) by positivity)
  have hmul : (P*T)ᴴ * (P*T) = T * (P*T) := by
    rw [conjTranspose_mul,hp.hermitian,ht.hermitian,Matrix.mul_assoc,
      ← Matrix.mul_assoc P,hp.idem]
  have hchar : H.charpoly = (Z.map GaussianInt.toComplex).charpoly := by
    rw [hz,show H = T * ((b:ℂ) • (P*T)) by rw [Matrix.mul_smul,← hmul],
      charpoly_mul_comm,Matrix.smul_mul,Matrix.mul_assoc,ht.idem]
  have hc (j : ℕ) : H.charpoly.coeff j ≠ 0 → 1 ≤ ‖H.charpoly.coeff j‖ := by
    rw [hchar,Matrix.charpoly_map,Polynomial.coeff_map]
    exact gaussian_integer_norm _
  have hr : H.rank = (P*T).rank := by
    unfold H
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
      (show (b:ℂ) ≠ 0 by positivity)),rank_conjTranspose_mul_self]
  have htr : H.trace.re = (b:ℝ)*(P*T).trace.re := by
    unfold H
    rw [trace_smul,hmul,trace_mul_comm,Matrix.mul_assoc,ht.idem]
    simp
  have hl := psd_trace_rank hps hc
  refine ⟨by rwa [← hr,← htr],?_⟩
  intro hne
  have hpos : 0 < (H.rank:ℝ) := by rw [hr]; exact_mod_cast positive_rank_of_ne_zero hne
  have h₁ : 1 ≤ ‖H‖ := by
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_one]
    exact hl.trans (psd_trace_le_rank_norm hps)
  simpa only [H,norm_smul,Complex.norm_natCast,l2_opNorm_conjTranspose_mul_self,sq] using h₁

theorem cleared_edge (hp : IsProjection P) (ht : IsProjection T)
    (hb : 0 < b) (hc : 0 < c)
    (U V : Block GaussianInt d d) (hu : U.map GaussianInt.toComplex = (b:ℂ) • P)
    (hv : V.map GaussianInt.toComplex = (c:ℂ) • T) :
    ((P*T).rank:ℝ) ≤ (b:ℝ)*c*(P*T).trace.re ∧
    (P*T ≠ 0 → 1 ≤ (b:ℝ)*c*‖P*T‖^2) := by
  have he : (U*V).map GaussianInt.toComplex = ((b*c:ℕ):ℂ) • (P*T) := by
    change GaussianInt.toComplex.mapMatrix (U*V) = _
    rw [map_mul,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,hu,hv,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,Nat.cast_mul]
  simpa only [Nat.cast_mul] using integral_product hp ht (Nat.mul_pos hb hc) (U*V) he

variable {V : Type*} {F : Coeff} {E : V → V → Prop} {z : ℝ}

/-- For any common clearing denominator b, the strict inequality b*z < 1
forces every tested product to vanish, with no dependence on dimension. -/
theorem Fits.exact_of_denominator {Q : Table V d} (hq : Fits F E z Q)
    (hb : 0 < b) (hz : (b:ℝ)*z < 1)
    (clear : ∀ v, ∃ U : Block GaussianInt d d, U.map GaussianInt.toComplex = (b:ℂ) • Q v) :
    Fits F E 0 Q := by
  refine ⟨hq.proj,hq.coeff,?_⟩
  intro u v he
  by_cases h : Q u * Q v = 0
  · rw [h,norm_zero]
  obtain ⟨U,hu⟩ := clear u
  obtain ⟨W,hw⟩ := clear v
  have h₁ := (cleared_edge (hq.proj u) (hq.proj v) hb hb U W hu hw).2 h
  have h₂ := (mul_le_mul_of_nonneg_left (hq.edge _ _ he) (Nat.cast_nonneg b)).trans_lt hz
  have h₃ : 0 ≤ (b:ℝ)*‖Q u * Q v‖ := by positivity
  rw [← sq,← mul_pow] at h₁
  nlinarith

theorem denominator_lower [Fintype V] {Q : Table V d} (hq : Fits F E z Q)
    (hb : 0 < b) (hgap : optimum F E d 0 < score Q)
    (clear : ∀ v, ∃ U : Block GaussianInt d d, U.map GaussianInt.toComplex = (b:ℂ) • Q v) :
    1 ≤ (b:ℝ)*z := by
  exact le_of_not_gt fun h => hgap.not_ge (hq.exact_of_denominator hb h clear).le_optimum

end BoundaryDomains
