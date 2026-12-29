import Statement.Inverse.AlgebraicInput.RootMeaning

/-! # Rational evaluation, degrees and the uniform scaling bound -/

noncomputable section
namespace BoundaryDomains.Isolator

open Filter Topology Polynomial

variable {A : Data} {c : Test} {x y z : ℝ} {m k : ℕ}

theorem eval_at (f : Coefs) (u : ℚ) : eval u (poly f) = atRat f u := by
  simp [poly,eval_finsetSum,atRat]

theorem aeval_poly (f : Coefs) (u : ℝ) :
    aeval u (poly f) = ∑ i : Fin f.1, (f.2 i:ℝ) * u^i.val := by
  simp [poly,aeval_C,aeval_X]

theorem cast_at (f : Coefs) (u : ℚ) :
    (atRat f u : ℝ) = aeval (u:ℝ) (poly f) := by
  rw [aeval_poly,atRat]
  push_cast
  rfl

theorem coefs_cover (p : ℚ[X]) : ∃ f : Coefs, poly f = p := by
  refine ⟨⟨p.natDegree+1,fun i => p.coeff i.val⟩,?_⟩
  exact (Fin.sum_univ_eq_sum_range (fun n => C (p.coeff n) * X^n) _).trans
    p.as_sum_range_C_mul_X_pow.symm

theorem degree_le (f : Coefs) : (poly f).natDegree ≤ f.1 := by
  exact natDegree_sum_le_of_forall_le _ _ (fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans i.isLt.le)

theorem scale_pos (f : Coefs) : 0 < scale f := by
  unfold scale
  positivity

theorem scaled_bound (f : Coefs) (hz : 0 ≤ z) (hu : z ≤ 4) :
    |aeval z (poly f)| ≤ (scale f:ℝ) := by
  rw [aeval_poly,scale]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (pow_nonneg hz _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hu _) (abs_nonneg _)

theorem interval_eval (c : Test) (z : ℝ) :
    aeval z (interval c).poly = (scale c.q:ℝ)⁻¹ * aeval z (poly c.q) := by
  simp [interval,aeval_C]

theorem eval_substitute (A : Data) (m k : ℕ) (u : ℚ) :
    eval u (substitute A m k) = atRat A.p ((u+k)/m) := by
  simp [substitute,eval_comp,eval_at,div_eq_mul_inv]

theorem aeval_substitute (A : Data) (m k : ℕ) (u : ℝ) :
    aeval u (substitute A m k) = aeval ((u+k)/m) (poly A.p) := by
  simp [substitute,aeval_comp,div_eq_mul_inv]

theorem degree_substitute (A : Data) (m k : ℕ) :
    (substitute A m k).natDegree ≤ A.p.1 := by
  have h : ((X + C (k:ℚ)) * C (m:ℚ)⁻¹).natDegree ≤ 1 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,add_zero]
    exact (natDegree_add_le _ _).trans (by simp)
  exact natDegree_comp_le.trans ((Nat.mul_le_mul (degree_le A.p) h).trans_eq (Nat.mul_one _))

end BoundaryDomains.Isolator
