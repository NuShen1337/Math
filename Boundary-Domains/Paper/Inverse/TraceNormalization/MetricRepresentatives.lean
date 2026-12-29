import Paper.Inverse.TraceNormalization.TracePreserved

/-! # Every complex scalar acts in the tracial quotient -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower} {A B : D.Rows} {w : ℂ}
variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {φ : R →+* D.Space}

theorem cross_trace (F : FiniteFactor τ) (hφ : PreservesStar φ)
    (hi : φ (algebraMap ℂ R Complex.I) = algebraMap ℂ D.Space Complex.I)
    {x y : R} (he : D.reduce A = φ x) (ha : D.controlled A)
    (hf : D.reduce B = φ y) (hb : D.controlled B) :
    Tendsto (fun i => mean ((A i)ᴴ * B i)) (D.ω : Filter D.index) (𝓝 (τ (star x*y))) := by
  exact oriented_trace (A := star A * B) F hφ hi _ (by rw [map_mul,← reduce_star,he,hf,map_mul,hφ])
    (ha.adj.mul hb)

theorem injective_metric (F : FiniteFactor τ) (hφ : PreservesStar φ)
    (hi : φ (algebraMap ℂ R Complex.I) = algebraMap ℂ D.Space Complex.I)
    {x : R} (he : D.reduce A = φ x) (ha : D.controlled A)
    (h : negligible D.ω (D := D.ord) A) : x = 0 := by
  have hl := (Complex.continuous_re.tendsto _).comp (cross_trace F hφ hi he ha he ha)
  have hv : Tendsto (fun i => hsSquare (A i)) (D.ω : Filter D.index)
      (𝓝 (squareTwo τ x)) :=
    hl.congr fun i => (hs_mean_re (A i)).symm
  exact (F.faithful x).mp (tendsto_nhds_unique hv h)

theorem metric_scale (F : FiniteFactor τ) (hφ : PreservesStar φ)
    (hi : φ (algebraMap ℂ R Complex.I) = algebraMap ℂ D.Space Complex.I)
    {x : R} (he : D.reduce A = φ x) (ha : D.controlled A) {z : ℂ}
    (hf : D.reduce B = φ (z • x)) (hb : D.controlled B) :
    negligible D.ω (D := D.ord) (B - z • A) := by
  have h₁ := (cross_trace F hφ hi hf hb hf hb).sub
    ((cross_trace F hφ hi hf hb he ha).const_mul z)
  have h₂ := (cross_trace F hφ hi he ha hf hb).sub
    ((cross_trace F hφ hi he ha he ha).const_mul z)
  have h := h₁.sub (h₂.const_mul (star z))
  rw [mul_smul_comm,mul_smul_comm,F.linear,F.linear,sub_self,sub_self,mul_zero,sub_zero] at h
  have ht := (Complex.continuous_re.tendsto _).comp h
  rw [Complex.zero_re] at ht
  apply ht.congr
  intro i
  simp only [Function.comp_apply,hs_mean_re,Pi.sub_apply,Pi.smul_apply,conjTranspose_sub,
    conjTranspose_smul,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_smul,mean_sub,
    mean_scale]
  congr 1
  ring

theorem metric_scalar (F : FiniteFactor τ) (hφ : PreservesStar φ)
    (hi : φ (algebraMap ℂ R Complex.I) = algebraMap ℂ D.Space Complex.I)
    {z : ℂ} (hf : D.reduce B = φ (algebraMap ℂ R z)) (hb : D.controlled B) :
    negligible D.ω (D := D.ord) (B - z • (1:D.Rows)) := by
  have hu : D.controlled (1 : D.Rows) := Tower.controlled.of_unitary (fun _ => one_mem _)
  rw [Algebra.algebraMap_eq_smul_one] at hf
  exact metric_scale F hφ hi (by rw [map_one,map_one]) hu hf hb

end BoundaryDomains.RankRing
