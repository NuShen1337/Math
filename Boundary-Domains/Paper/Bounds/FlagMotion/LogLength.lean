import Paper.Bounds.FlagMotion.JointLogSpread

/-! # The unsquared path length estimate for the logarithmic spectrum -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor intervalIntegral Forms
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d : ℕ} {M N Z : Square d}
variable {V : Type} [Fintype V] {P : Table V d} {Q : ℝ → Table V d}
variable {X Y : ℝ → Square d} {T : ℝ}

theorem flag_unit_speed (hu : Zᴴ*Z = 1) (h : M*N = 1)
    (z : Fin d → ℝ) (hz : ∑ i, (z i)^2 = 1) (J : Square d) (s : ℝ) :
    (∑ i, z i * (pair J (flagSlice N Z i)-s)) ≤
      Real.sqrt (energy (J + (-s) • (1 : Square d))) := by
  let A := J + (-s) • (1 : Square d)
  let B := ∑ i, z i • flagSlice N Z i
  have he : energy B = 1 := (flag_energy hu h z).trans hz
  rw [← flag_pair hu h z]
  have hn := energy_nonneg (A + (-pair A B) • B)
  rw [energy_expand,he] at hn
  have hl : (pair A B)^2 ≤ energy A := by nlinarith
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hl))

theorem log_length (hq : IsPath P Q) (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i))
    (hy : Transport Q X Y) (hT : 0 < T) :
    Real.sqrt (∑ i, (logList (metric_pos (hy.reciprocal T hT.le)) i-T*score P)^2) ≤
      ∫ t in (0:ℝ)..T, Real.sqrt (energy (mass (Q t) + (-score P) • (1 : Square d))) := by
  let h := metric_pos (hy.reciprocal T hT.le)
  let U : Frame d := h.isHermitian.eigenvectorUnitary
  let x := fun i => logList h i - T*score P
  let b := Real.sqrt (∑ i, (x i)^2)
  let f := fun t => Real.sqrt (energy (mass (Q t) + (-score P) • (1 : Square d)))
  change b ≤ ∫ t in (0:ℝ)..T, f t
  by_cases hb : b = 0
  · rw [hb]
    exact integral_nonneg hT.le (fun t _ => Real.sqrt_nonneg _)
  let z := fun i => x i / b
  have hs : b^2 = ∑ i, (x i)^2 := Real.sq_sqrt (by positivity)
  have hz : ∑ i, (z i)^2 = 1 := by
    simp only [z,div_pow,← Finset.sum_div,← hs,div_self (pow_ne_zero 2 hb)]
  have hx : (∑ i, z i * x i) = b := by
    simp only [z,div_mul_eq_mul_div,← Finset.sum_div,← sq,← hs]
    field_simp
  have hm : ContinuousOn (fun t => mass (Q t)) (Set.Icc (0:ℝ) T) :=
    fun t ht => (mass_deriv (hq.2 t ht.1)).continuousAt.continuousWithinAt
  have hc : ContinuousOn f (Set.Icc (0:ℝ) T) :=
    Real.continuous_sqrt.comp_continuousOn
      (energy_continuous.comp_continuousOn (hm.add continuousOn_const))
  have hd t (ht : 0 ≤ t) := flag_derivative hy ht (hp t ht) (frame_cancel U) z (score P)
  have hi := sub_le_integral_of_hasDeriv_right_of_le
    (g:=fun t => 2*∑ i, z i * (flagGain (Y t) (U:Square d) i-t*score P))
    (g':=fun t => 2*∑ i, z i * (pair (mass (Q t)) (flagSlice (Y t) (U:Square d) i)-score P))
    (φ:=fun t => 2*f t) hT.le
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ht.1.le).hasDerivWithinAt)
    ((hc.integrableOn_Icc (μ:=MeasureTheory.volume)).const_mul 2)
    (fun t ht => mul_le_mul_of_nonneg_left
      (flag_unit_speed (frame_cancel U) (hy.reciprocal t ht.1.le) z hz (mass (Q t)) (score P))
      (by norm_num))
  have hzero (i : Fin d) : flagGain (Y 0) (U:Square d) i = 0 := by
    rw [hy.startInv,flagGain,prefix_zero (frame_cancel U),prefix_zero (frame_cancel U),sub_zero]
  have he (i : Fin d) : flagGain (Y T) (U:Square d) i = logList h i :=
    flag_endpoint h (reciprocal_gram (hy.reciprocal T hT.le)) i
  simp only [he,hzero,zero_mul,sub_zero,mul_zero,sum_const_zero,integral_const_mul] at hi
  change 2*(∑ i, z i*x i) ≤ 2*(∫ t in (0:ℝ)..T, f t) at hi
  rw [hx] at hi
  linarith

end BoundaryDomains.Bounds.Flow
