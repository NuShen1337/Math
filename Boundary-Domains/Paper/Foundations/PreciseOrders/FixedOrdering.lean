import Paper.Foundations.Resources.Experiment
import Paper.Foundations.Resources.Limits

/-! # Actual right limits with the physical order fixed before shrinking the error -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Filter Topology Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ENat

variable {V : Type*} {E : V → V → Prop} {d b c : ℕ}
variable {z ε t : ℝ} {P Q : Square d} {F : Coeff}

theorem rational_fixed_tendsto [Fintype V] (E : V → V → Prop) (hd : 0 < d) :
    Tendsto (optimum .rational E d) (𝓝[>] 0) (𝓝 (optimum .real E d 0)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h : Reaches .real E 0 (optimum .real E d 0) d :=
      (reaches_iff hd le_rfl).mpr le_rfl
    exact ha.trans_le ((reaches_iff hd (le_of_lt hz)).mp (h.rational_of_real hz))
  · intro a ha
    obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := exists_lt_of_csInf_lt
      (show {s | ∃ z : ℝ, 0 < z ∧ optimum .rational E d z = s}.Nonempty from
        ⟨_,1,zero_lt_one,rfl⟩) ((rational_fixed_limit E hd).trans_lt ha)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hw)]
      with z hz h
    exact (optimum_mono .rational E d (le_of_lt hz) (le_of_lt h)).trans_lt he

theorem both_orders [Fintype V] (E : V → V → Prop) :
    (sSup {a | ∃ d : ℕ, 0 < d ∧ limUnder (𝓝[>] 0) (optimum .rational E d) = a} =
      strict .complex E) ∧
    Tendsto (envelope .rational E) (𝓝[>] 0) (𝓝 (soft .complex E)) := by
  constructor
  · rw [← rational_iterated_limit E]
    congr 1
    ext a
    refine exists_congr fun d => and_congr_right fun hd => ?_
    rw [(rational_fixed_tendsto E hd).limUnder_eq,rational_fixed_limit E hd]
  · rw [← soft_invariant .rational]
    exact envelope_tendsto _ _

end BoundaryDomains.OrderAudit
