import Theoretical.Foundations.Tables.Compactness

/-! # Closedness of fixed-order real projection ranks at zero -/

noncomputable section
namespace BoundaryDomains.GridCost

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r m n b N : ℕ} {A B : Block ℂ d r} {P Q : Square d}
variable {V : Type*} {E : V → V → Prop} {η z τ : ℝ}

open Filter Topology

variable [Fintype V]

theorem limit_ranks (s : V → ℕ)
    (h : ∀ t : ℝ, 0 < t → ∃ T : Table V d, Fits .real E t T ∧ ∀ v, (T v).rank = s v) :
    ∃ T : Table V d, Fits .real E 0 T ∧ ∀ v, (T v).rank = s v := by
  obtain ⟨a,_,ha,ha0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose T ht hr using fun i => h (a i) (ha i)
  have hball (i : ℕ) : T i ∈ Metric.closedBall (0 : Table V d) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun v => ((ht i).proj v).norm_le_one
  obtain ⟨Q,_,φ,hφ,hQ⟩ := (isCompact_closedBall _ _).tendsto_subseq hball
  have lim (v : V) : Tendsto (fun i => T (φ i) v) atTop (𝓝 (Q v)) :=
    tendsto_pi_nhds.mp hQ v
  have proj (v : V) : IsProjection (Q v) := by
    constructor
    · change star (Q v) = Q v
      exact tendsto_nhds_unique ((lim v).star.congr'
        (Eventually.of_forall fun i => ((ht (φ i)).proj v).hermitian)) (lim v)
    · exact tendsto_nhds_unique (((lim v).mul (lim v)).congr'
        (Eventually.of_forall fun i => ((ht (φ i)).proj v).idem)) (lim v)
  refine ⟨Q,⟨proj,?_,?_⟩,?_⟩
  · intro v i j
    have hc : IsClosed {x | Coeff.real.admits x} := isClosed_eq Complex.continuous_im continuous_const
    exact hc.mem_of_tendsto (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (lim v) i) j)
      (Eventually.of_forall fun n => (ht (φ n)).coeff v i j)
  · intro u v e
    exact le_of_tendsto_of_tendsto ((lim u).mul (lim v)).norm
      (ha0.comp hφ.tendsto_atTop) (Eventually.of_forall fun n => (ht (φ n)).edge u v e)
  · intro v
    have hh : (Q v).trace = (s v:ℂ) := by
      have hc : Continuous (fun A : Square d => A.trace) := continuous_id.matrix_trace
      refine tendsto_nhds_unique (((hc.tendsto _).comp (lim v)).congr' ?_) tendsto_const_nhds
      exact Eventually.of_forall fun i => ((ht (φ i)).proj v).trace_eq_rank.trans
        (congrArg (fun k : ℕ => (k:ℂ)) (hr (φ i) v))
    rw [(proj v).trace_eq_rank] at hh
    exact_mod_cast hh

theorem stabilize_ranks (E : V → V → Prop) (d : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ T : Table V d, Fits .real E t T →
      ∃ Q : Table V d, Fits .real E 0 Q ∧ ∀ v, (Q v).rank = (T v).rank := by
  have test : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ s : V → Fin (d+1),
      (∃ T : Table V d, Fits .real E t T ∧ ∀ v, (T v).rank = (s v).val) →
        ∃ Q : Table V d, Fits .real E 0 Q ∧ ∀ v, (Q v).rank = (s v).val := by
    rw [eventually_all]
    intro s
    by_cases h : ∀ t : ℝ, 0 < t → ∃ T : Table V d, Fits .real E t T ∧
        ∀ v, (T v).rank = (s v).val
    · exact Eventually.of_forall fun _ _ => limit_ranks _ h
    obtain ⟨w,hw,hg⟩ := not_forall.mp h |>.imp fun _ => not_imp.mp
    filter_upwards [(gt_mem_nhds hw : ∀ᶠ t : ℝ in 𝓝 0, t < w).filter_mono nhdsWithin_le_nhds] with t ht
    rintro ⟨T,hT,hR⟩
    exact (hg ⟨T,hT.widen ht.le,hR⟩).elim
  filter_upwards [test] with t h
  intro T hT
  let s : V → Fin (d+1) := fun v => ⟨(T v).rank,
    Nat.lt_succ_of_le ((rank_le_card_height _).trans_eq (Fintype.card_fin _))⟩
  exact h s ⟨T,hT,fun _ => rfl⟩

end BoundaryDomains.GridCost
