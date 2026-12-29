import Theoretical.Bounds.RankPatterns.FinitePatterns

/-! # Trace continuity preserves the entire rank tuple at the first window -/

noncomputable section
namespace BoundaryDomains.Bounds.Patterns

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type} {F : Coeff} {E : V → V → Prop}
  {d n : ℕ} {P Q : Table V d} {A : Square d} {z w : ℝ} {r s : V → ℕ}

open Filter Topology

theorem windows_nonempty (F : Coeff) (E : V → V → Prop) (hr : ∀ i, r i ≤ d) :
    (windows F E d r).Nonempty :=
  ⟨1,zero_le_one,within_one F E hr⟩

theorem windows_bounded (F : Coeff) (E : V → V → Prop) (d : ℕ) (r : V → ℕ) :
    BddBelow (windows F E d r) :=
  ⟨0,fun _ h => h.1⟩

theorem threshold_le (hz : 0 ≤ z) (hr : r ∈ feasible F E d z) :
    threshold F E d r ≤ z :=
  csInf_le (windows_bounded F E d r) ⟨hz,hr⟩

theorem above_threshold (hr : ∀ i, r i ≤ d) (hz : threshold F E d r < z) :
    r ∈ feasible F E d z := by
  obtain ⟨a,⟨_,P,hP,hp⟩,ha⟩ := exists_lt_of_csInf_lt (windows_nonempty F E hr) hz
  exact ⟨P,hP.widen ha.le,hp⟩

theorem closed_at_threshold [Fintype V] (hc : IsClosed {x | F.admits x}) (E : V → V → Prop)
    (hr : ∀ i, r i ≤ d) : r ∈ feasible F E d (threshold F E d r) := by
  obtain ⟨z,_,hz,ht⟩ := exists_seq_strictAnti_tendsto (threshold F E d r)
  choose P hP hp using fun n => above_threshold hr (hz n)
  have hb : ∀ n, P n ∈ Metric.closedBall (0 : Table V d) 1 := by
    intro n
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun v => ((hP n).proj v).norm_le_one
  obtain ⟨Q,_,φ,hφ,hQ⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have lim (v : V) : Tendsto (fun n => P (φ n) v) atTop (𝓝 (Q v)) :=
    tendsto_pi_nhds.mp hQ v
  have proj (v : V) : IsProjection (Q v) := by
    constructor
    · change star (Q v) = Q v
      exact tendsto_nhds_unique ((lim v).star.congr'
        (Eventually.of_forall fun n => ((hP (φ n)).proj v).hermitian)) (lim v)
    · exact tendsto_nhds_unique (((lim v).mul (lim v)).congr'
        (Eventually.of_forall fun n => ((hP (φ n)).proj v).idem)) (lim v)
  refine ⟨Q,⟨proj,?_,?_⟩,?_⟩
  · intro v i j
    exact hc.mem_of_tendsto (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (lim v) i) j)
      (Eventually.of_forall fun n => (hP (φ n)).coeff v i j)
  · intro u v e
    exact le_of_tendsto_of_tendsto ((lim u).mul (lim v)).norm (ht.comp hφ.tendsto_atTop)
      (Eventually.of_forall fun n => (hP (φ n)).edge u v e)
  · intro v
    have htr : Tendsto (fun n => (P (φ n) v).trace) atTop (𝓝 (Q v).trace) :=
      (continuous_id.matrix_trace.tendsto _).comp (lim v)
    have htr' : (Q v).trace = (r v:ℂ) :=
      tendsto_nhds_unique (htr.congr' (Eventually.of_forall fun n => by
        rw [((hP (φ n)).proj v).trace_eq_rank,hp])) tendsto_const_nhds
    rw [(proj v).trace_eq_rank] at htr'
    exact_mod_cast htr'

end BoundaryDomains.Bounds.Patterns
