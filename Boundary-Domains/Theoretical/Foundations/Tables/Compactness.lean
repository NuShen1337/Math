import Statement.Foundations.Experiments.Definitions
import Theoretical.Foundations.Tables.Endpoints
import Mathlib.LinearAlgebra.Trace

/-! # Closing a fixed order in the complex domain

Rank is generally discontinuous. On projections the trace supplies the
continuous extension needed for the limiting argument.
-/

noncomputable section
namespace BoundaryDomains

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ENat

variable {d b : ℕ} {V : Type*} {E : V → V → Prop} {τ : ℝ}

section
variable {K : Type} [RCLike K]

theorem IsProjection.norm_le_one {P : Block K d d} (hp : IsProjection P) : ‖P‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [hp.hermitian, hp.idem] at h
  nlinarith

theorem IsProjection.trace_eq_rank {P : Block K d d} (hp : IsProjection P) :
    P.trace = (P.rank : K) := by
  have h : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P ∘ₗ Matrix.toLin' P = _
    rw [← Matrix.toLin'_mul, hp.idem]
  have tr := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr h).trace
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin d)),
      LinearMap.toMatrix_eq_toMatrix'] at tr
  change (LinearMap.toMatrix' (LinearMap.toMatrix'.symm P)).trace = _ at tr
  rw [LinearEquiv.apply_symm_apply] at tr
  exact tr

end

variable [Fintype V]

theorem traceScore_eq {P : Table V d} (hp : ∀ v, IsProjection (P v)) :
    traceScore P = score P := by
  unfold score traceScore totalRank
  rw [Nat.cast_sum]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by rw [(hp v).trace_eq_rank]; simp

theorem traceScore_continuous : Continuous (traceScore (V := V) (d := d)) := by
  unfold traceScore
  refine Continuous.div_const (continuous_finsetSum _ fun v _ => ?_) _
  exact Complex.continuous_re.comp (continuous_apply v).matrix_trace

/-- One subsequence works simultaneously for every vertex and edge. -/
theorem close_fixed_order_in {F H : Coeff} (hc : IsClosed {x | H.admits x})
    (hi : ∀ x, F.admits x → H.admits x) (h : ∀ z : ℝ, 0 < z → Reaches F E z τ d) :
    Reaches H E 0 τ d := by
  obtain ⟨z, _, hz, hz0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose P hp ht using fun n => (h (z n) (hz n)).2
  have bounded : ∀ n, P n ∈ Metric.closedBall (0 : Table V d) 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun v => ((hp n).proj v).norm_le_one
  obtain ⟨Q, _, φ, hφ, hQ⟩ := (isCompact_closedBall _ _).tendsto_subseq bounded
  have lim (v : V) : Tendsto (fun n => P (φ n) v) atTop (𝓝 (Q v)) :=
    tendsto_pi_nhds.mp hQ v
  have proj (v : V) : IsProjection (Q v) := by
    constructor
    · change star (Q v) = Q v
      exact tendsto_nhds_unique ((lim v).star.congr'
        (Eventually.of_forall fun n => ((hp (φ n)).proj v).hermitian)) (lim v)
    · exact tendsto_nhds_unique (((lim v).mul (lim v)).congr'
        (Eventually.of_forall fun n => ((hp (φ n)).proj v).idem)) (lim v)
  refine ⟨(h 1 zero_lt_one).1, Q, ⟨proj, ?_, ?_⟩, ?_⟩
  · intro v i j
    exact hc.mem_of_tendsto (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (lim v) i) j)
      (Eventually.of_forall fun n => hi _ ((hp (φ n)).coeff v i j))
  · intro u v e
    exact le_of_tendsto_of_tendsto ((lim u).mul (lim v)).norm
      (hz0.comp hφ.tendsto_atTop) (Eventually.of_forall fun n => (hp (φ n)).edge u v e)
  · rw [← traceScore_eq proj]
    refine ge_of_tendsto ((traceScore_continuous.tendsto Q).comp hQ) ?_
    exact Eventually.of_forall fun n => by
      change τ ≤ traceScore (P (φ n))
      rw [traceScore_eq (hp (φ n)).proj]
      exact ht (φ n)

theorem close_fixed_order {F : Coeff} (h : ∀ z : ℝ, 0 < z → Reaches F E z τ d) :
    Reaches .complex E 0 τ d :=
  close_fixed_order_in (by simp [Coeff.admits])
    (fun _ _ => trivial) h

theorem rational_closure (h : ∀ z : ℝ, 0 < z → Reaches .rational E z τ d) :
    Reaches .real E 0 τ d := by
  apply close_fixed_order_in _ _ h
  · exact isClosed_eq Complex.continuous_im continuous_const
  · rintro _ ⟨q,rfl⟩
    simp [Coeff.admits]

/-- Shrinking the window at one fixed positive complex order recovers its
strict optimum. -/
theorem fixed_order_limit (E : V → V → Prop) (hd : 0 < d) :
    sInf {s | ∃ z : ℝ, 0 < z ∧ optimum .complex E d z = s} =
      optimum .complex E d 0 := by
  let S := {s | ∃ z : ℝ, 0 < z ∧ optimum .complex E d z = s}
  have low : ∀ s ∈ S, optimum .complex E d 0 ≤ s := by
    rintro _ ⟨z,hz,rfl⟩
    exact optimum_mono _ _ _ le_rfl hz.le
  refine le_antisymm ((reaches_iff hd le_rfl).mp ?_)
    (le_csInf (show S.Nonempty from ⟨_,1,zero_lt_one,rfl⟩) low)
  apply close_fixed_order (F := .complex)
  intro z hz
  exact (reaches_iff hd hz.le).mpr (csInf_le ⟨_,low⟩ (show _ ∈ S from ⟨z,hz,rfl⟩))

/-- A score above the strict endpoint escapes every fixed finite budget.
No density assumption is needed in this direction. -/
theorem escape_budget (F : Coeff) (ht : strict .complex E < τ) (b : ℕ) :
    ∃ z : ℝ, 0 < z ∧ ∀ w : ℝ, w ≤ z → (b : ℕ∞) < cost F E w τ := by
  induction b with
  | zero =>
    refine ⟨1, zero_lt_one, fun w _ => lt_of_not_ge ?_⟩
    intro hb
    obtain ⟨d,hle,hd,_⟩ := cost_le_iff.mp hb
    omega
  | succ b ih =>
    obtain ⟨u,hu,hu'⟩ := ih
    have missing : ∃ v : ℝ, 0 < v ∧ ¬ Reaches F E v τ (b+1) := by
      by_contra! hm
      obtain ⟨hd,P,hp,hs⟩ := close_fixed_order hm
      exact ht.not_ge (hs.trans (hp.le_envelope hd))
    obtain ⟨v,hv,hv'⟩ := missing
    refine ⟨min u v, lt_min hu hv, fun w hw => lt_of_not_ge ?_⟩
    intro hb
    obtain ⟨d,hd,hr⟩ := cost_le_iff.mp hb
    rcases Nat.eq_or_lt_of_le hd with rfl | hlt
    · exact hv' (hr.relax (hw.trans (min_le_right _ _)) le_rfl)
    · exact (hu' w (hw.trans (min_le_left _ _))).not_ge
        (cost_le_iff.mpr ⟨d, Nat.le_of_lt_succ hlt, hr⟩)

end BoundaryDomains
