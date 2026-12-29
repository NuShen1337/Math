import Statement.Bounds.Spectra.LogMatrix

/-! # The determinant at a shift and the coefficient at the nullity -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Filter Real Topology
open scoped Classical

variable {x y s t : ℝ}

open Matrix Polynomial
open scoped ComplexOrder Matrix

variable {n : ℕ} {H : Square n}

theorem shifted (hH : H.PosSemidef) (hn : 0 < n) (ht : H.trace = n) (s : ℝ) :
    (H + Matrix.scalar _ (s:ℂ)).det = (determinant s (read hH hn ht) : ℂ) := by
  let e := hH.isHermitian.eigenvalues
  have h := Matrix.eval_charpoly H (-(s:ℂ))
  rw [hH.isHermitian.charpoly_eq,Polynomial.eval_prod,map_neg,
    show -Matrix.scalar _ (s:ℂ) - H = -(H + Matrix.scalar _ (s:ℂ)) by abel,det_neg] at h
  have he (i : Fin n) : Polynomial.eval (-(s:ℂ)) (X-C (e i:ℂ)) =
      (-1:ℂ)*((e i+s:ℝ):ℂ) := by
    simp only [eval_sub,eval_X,eval_C,Complex.ofReal_add]
    ring
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card (Fin n)) (by norm_num : (-1:ℂ) ≠ 0))
  rw [← h]
  change (∏ i, Polynomial.eval (-(s:ℂ)) (X-C (e i:ℂ))) =
    _ * ((∏ i, (e i + s)) : ℝ)
  simp only [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Complex.ofReal_prod]

theorem coeff_at_nullity (hH : H.IsHermitian) :
    let e := hH.eigenvalues
    let u := Finset.univ.filter fun i => e i = 0
    let v := Finset.univ.filter fun i => ¬e i = 0
    H.charpoly.coeff u.card = (-1:ℂ)^v.card * ∏ i ∈ v, (e i:ℂ) := by
  intro e u v
  have hc : H.charpoly = X^u.card * ∏ i ∈ v, (X - C (e i:ℂ)) := by
    rw [hH.charpoly_eq]
    change (∏ i, (X - C (e i:ℂ))) = _
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => e i = 0)]
    congr 1
    have ht : ∏ i ∈ u, (X - C (e i:ℂ)) = ∏ _ ∈ u, X := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [(Finset.mem_filter.mp hi).2]
    exact ht.trans (Finset.prod_const _)
  have hmul (p : ℂ[X]) : (X ^ u.card * p).coeff u.card = p.coeff 0 := by
    simpa only [zero_add] using coeff_X_pow_mul p u.card 0
  rw [hc,hmul,coeff_zero_eq_eval_zero,Polynomial.eval_prod]
  simp only [eval_sub,eval_X,eval_C,zero_sub,Finset.prod_neg]

theorem pseudo_in_base {K : Type*} [Field K] (φ : K →+* ℂ)
    (A : Matrix (Fin n) (Fin n) K) (hA : A.map φ = H)
    (hH : H.PosSemidef) (hn : 0 < n) (ht : H.trace = n) :
    ∃ z : K, φ z = (pseudoDet (read hH hn ht) : ℂ) := by
  let e := hH.isHermitian.eigenvalues
  let u := Finset.univ.filter fun i => e i = 0
  let v := Finset.univ.filter fun i => ¬e i = 0
  refine ⟨(-1:K)^v.card * A.charpoly.coeff u.card,?_⟩
  rw [map_mul,map_pow,map_neg,map_one,← Polynomial.coeff_map,← Matrix.charpoly_map,hA]
  have hc := coeff_at_nullity hH.isHermitian
  change H.charpoly.coeff u.card = (-1:ℂ)^v.card * ∏ i ∈ v, (e i:ℂ) at hc
  rw [hc,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
  change _ = (((∏ i, if e i = 0 then 1 else e i) : ℝ) : ℂ)
  rw [Finset.prod_ite,Finset.prod_const_one,one_mul,Complex.ofReal_prod]

end BoundaryDomains.Bounds.LogPotential
