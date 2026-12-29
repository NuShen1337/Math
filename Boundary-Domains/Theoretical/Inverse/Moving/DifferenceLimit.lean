import Theoretical.Inverse.Moving.ProjectionMinimum
import Theoretical.Inverse.Moving.IndexContinuity
import Mathlib.Tactic.Module

/-! # A difference quotient paired with the limiting eigenprojection -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem pair_line (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hp : IsProjection P) (hu : line A B s * Q = u • Q)
    (hv : line A B t * P = v • P) :
    (t-s) • (P*B*Q) = (u-v) • (P*Q) := by
  have hk : P * line A B t = v • P := by
    have hh := congrArg star hv
    simpa only [star_mul,star_smul,star_trivial,(line_hermitian ha hb t).eq,
      star_eq_conjTranspose,hp.hermitian] using hh
  calc
    _ = P * ((line A B s - line A B t)*Q) := by
      rw [line,line,sub_sub_sub_cancel_left,← sub_smul]
      simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.sub_mul,Matrix.mul_sub,hu,← Matrix.mul_assoc,hk,
        Matrix.mul_smul,Matrix.smul_mul,sub_smul]

theorem pair_estimate (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hp : IsProjection P) (hu : line A B s * Q = u • Q)
    (hv : line A B t * P = v • P) (hst : s < t)
    {K : ℝ} (h : v+K*t ≤ u+K*s) : K*‖P*Q‖ ≤ ‖P*B*Q‖ := by
  have he := congrArg norm (pair_line ha hb hp hu hv)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hst)] at he
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hst)
  rw [he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((show (t-s)*K ≤ u-v by linarith).trans (le_abs_self _))
    (norm_nonneg _)

theorem limit_projection (ha : A.IsHermitian) (hb : B.IsHermitian) (i : Fin d)
    {K : ℝ} (ht : 0 < t)
    (hmin : ∀ s : ℝ, 0 ≤ s → s < t → values (line_hermitian ha hb t) i + K*t ≤
      values (line_hermitian ha hb s) i + K*s) :
    ∃ P : Square d, IsProjection P ∧ ‖P‖ = 1 ∧
      line A B t * P = values (line_hermitian ha hb t) i • P ∧ K ≤ ‖P*B*P‖ := by
  let s := fun n : ℕ => t-t/((n:ℝ)+1)
  have hs : Tendsto s atTop (𝓝 t) := by
    have hg : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop
    have hd := (tendsto_const_nhds (x:=t)).div_atTop hg
    simpa only [sub_zero] using (tendsto_const_nhds (x:=t)).sub hd
  choose Q hp hn hv using fun n => projection_at (line_hermitian ha hb (s n)) i
  obtain ⟨P,σ,hσ,hP⟩ := unit_subsequence Q hn
  obtain ⟨h₁,h₂⟩ := projection_limit hP (fun n => hp _) (fun n => hn _)
  have hu := hs.comp hσ.tendsto_atTop
  have h₃ : line A B t * P = values (line_hermitian ha hb t) i • P :=
    tendsto_nhds_unique (((line_continuous A B).continuousAt.tendsto.comp hu).mul hP)
      ((((value_continuous ha hb i).continuousAt.tendsto.comp hu).smul hP).congr'
        (Eventually.of_forall fun n => (hv (σ n)).symm))
  refine ⟨P,h₁,h₂,h₃,?_⟩
  have hh : K*‖P*P‖ ≤ ‖P*B*P‖ := by
    refine le_of_tendsto_of_tendsto ((hP.const_mul P).norm.const_mul K)
      (hP.const_mul (P*B)).norm (Eventually.of_forall fun n => ?_)
    have hlt : s (σ n) < t := sub_lt_self _ (by positivity)
    have hle : 0 ≤ s (σ n) := sub_nonneg.mpr
      (div_le_self ht.le (by simp))
    exact pair_estimate ha hb h₁ (hv _) h₃ hlt (hmin _ hle hlt)
  simpa [h₁.idem,h₂] using hh

end BoundaryDomains.Clock.Curve
