import Statement.Foundations.Experiments.GameData
import Theoretical.Foundations.Costs.Penalty
import Paper.Foundations.Resources.Limits

/-! # From a norm bound to the per-edge trace window and the total penalty -/

noncomputable section
namespace BoundaryDomains

open Filter Topology Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type*} [Fintype V] {E : V → V → Prop} {d : ℕ} {z ε l : ℝ}

theorem trace_cross {P Q : Square d} (hp : IsProjection P) (hq : IsProjection Q) :
    ((P * Q)ᴴ * (P * Q)).trace = (P * Q).trace := by
  rw [conjTranspose_mul,hp.hermitian,hq.hermitian,Matrix.mul_assoc,
    ← Matrix.mul_assoc P,hp.idem,trace_mul_comm,Matrix.mul_assoc,hq.idem]

theorem trace_nonneg_cross {P Q : Square d} (hp : IsProjection P) (hq : IsProjection Q) :
    0 ≤ (P * Q).trace.re := by
  have h := badCount_trace (P * Q) 0
  rw [trace_cross hp hq] at h
  simpa using h

theorem norm_trace_bound {A : Square d} (ha : ‖A‖ ≤ z) :
    (Aᴴ * A).trace.re ≤ (d:ℝ)*z^2 := by
  obtain ⟨U,hu⟩ := diagonalized A
  have h : ‖(A * U.val)ᴴ * (A * U.val)‖ ≤ z^2 := by
    rw [l2_opNorm_conjTranspose_mul_self,CStarRing.norm_mul_coe_unitary,← sq]
    exact pow_le_pow_left₀ (norm_nonneg A) ha _
  rw [hu,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (sq_nonneg _)] at h
  rw [← squaredValues_sum]
  have hb : ∀ i, squaredValues A i ≤ z^2 := by
    intro i
    have hi := h i
    rw [Complex.norm_real,Real.norm_eq_abs] at hi
    exact (le_abs_self _).trans hi
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)

omit [Fintype V] in
theorem Fits.trace_window {P : Table V d} {F : Coeff} (h : Fits F E z P)
    (u v : V) (e : E u v) : (P u * P v).trace.re ≤ (d:ℝ)*z^2 := by
  rw [← trace_cross (h.proj u) (h.proj v)]
  exact norm_trace_bound (h.edge u v e)

theorem traceError_nonneg (E : V → V → Prop) {P : Table V d}
    (hp : ∀ v, IsProjection (P v)) : 0 ≤ traceError E P := by
  simpa using violations_trace E P hp 0

theorem traceError_le (hd : 0 < d) (he : 0 ≤ ε) {P : Table V d}
    (h : ∀ u v, E u v → (P u * P v).trace.re ≤ (d:ℝ)*ε) :
    traceError E P ≤ (Fintype.card V:ℝ)^2*ε := by
  unfold traceError
  apply (div_le_iff₀ (by positivity : (0:ℝ) < d)).mpr
  calc
    _ ≤ ∑ _v : V, ∑ _u : V, (d:ℝ)*ε := by
      refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
      split
      · exact h u v ‹_›
      · positivity
    _ = _ := by simp; ring

theorem rewardedScores_nonempty (E : V → V → Prop) (l : ℝ) :
    (rewardedScores E l).Nonempty := by
  exact ⟨_,1,one_pos,0,(fits_zero .complex E 1 (le_refl (0:ℝ))).proj,rfl⟩

theorem rewardedScores_bdd (E : V → V → Prop) (hl : 0 ≤ l) :
    BddAbove (rewardedScores E l) := by
  refine ⟨(Fintype.card V:ℝ),?_⟩
  rintro _ ⟨_,_,P,h,rfl⟩
  exact (sub_le_self _ (mul_nonneg hl (traceError_nonneg E h))).trans (score_le P)

theorem traceSpectrum_nonempty (E : V → V → Prop) (he : 0 ≤ ε) :
    (traceSpectrum E ε).Nonempty := by
  refine ⟨_,1,one_pos,0,(fits_zero .complex E 1 (le_refl (0:ℝ))).proj,?_,rfl⟩
  intro u v _
  simpa using he

theorem traceSpectrum_bdd (E : V → V → Prop) (ε : ℝ) : BddAbove (traceSpectrum E ε) := by
  refine ⟨(Fintype.card V:ℝ),?_⟩
  rintro _ ⟨_,_,P,_,_,rfl⟩
  exact score_le P

end BoundaryDomains
