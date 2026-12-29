import Statement.Foundations.WindowPrices.WitnessLoss
import Paper.Foundations.Costs.UnitaryCost
import Paper.Foundations.Resources.Limits
import Paper.Foundations.Resources.Queries

/-! # The signed difference of two limit orders for the unitary objective -/

noncomputable section
namespace BoundaryDomains.Pricing

open Matrix Filter Topology Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {E : V → V → Prop} {d : ℕ}

theorem order_tendsto (E : V → V → Prop) (hd : 0 < d) :
    Tendsto (optimum .complex E d) (𝓝[>] 0) (𝓝 (optimum .complex E d 0)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ha.trans_le (optimum_mono _ _ _ le_rfl (le_of_lt hz))
  · intro a ha
    obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := exists_lt_of_csInf_lt
      (show {s | ∃ z : ℝ, 0 < z ∧ optimum .complex E d z = s}.Nonempty from
        ⟨_,1,zero_lt_one,rfl⟩) ((fixed_order_limit E hd).trans_lt ha)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hw)]
      with z hz h
    exact (optimum_mono .complex E d (le_of_lt hz) (le_of_lt h)).trans_lt he

theorem fixed_price (E : V → V → Prop) (hd : 0 < d) :
    Tendsto (priceAt E d) (𝓝[>] 0) (𝓝 (priceAt E d 0)) := by
  have h : Tendsto (fun z => (Fintype.card V:ℝ) - optimum .complex E d z)
      (𝓝[>] 0) (𝓝 ((Fintype.card V:ℝ) - optimum .complex E d 0)) :=
    tendsto_const_nhds.sub (order_tendsto E hd)
  rw [show priceAt E d 0 = _ from (Residual.unitary_cost E hd le_rfl).csInf_eq]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (Residual.unitary_cost E hd (le_of_lt hz)).csInf_eq.symm

theorem least_price (E : V → V → Prop) {z : ℝ} (hz : 0 ≤ z) :
    sInf {r | ∃ d, 0 < d ∧ priceAt E d z = r} =
      (Fintype.card V:ℝ) - envelope .complex E z := by
  let S := {r | ∃ d, 0 < d ∧ priceAt E d z = r}
  have hb : (Fintype.card V:ℝ) - envelope .complex E z ∈ lowerBounds S := by
    rintro _ ⟨d,hd,rfl⟩
    rw [priceAt,(Residual.unitary_cost E hd hz).csInf_eq]
    exact sub_le_sub_left (optimum_le_envelope _ _ hd hz) _
  refine le_antisymm ?_ (le_csInf ⟨_,1,one_pos,rfl⟩ hb)
  rw [le_sub_comm]
  refine envelope_le hz fun n hn P hp => hp.le_optimum.trans ?_
  have h : sInf S ≤ priceAt E n z := csInf_le ⟨_,hb⟩ ⟨n,hn,rfl⟩
  rw [priceAt,(Residual.unitary_cost E hn hz).csInf_eq] at h
  exact le_sub_comm.mp h

theorem signed_exchange (E : V → V → Prop) :
    soft .complex E - strict .complex E =
      sInf {r | ∃ d, 0 < d ∧ limUnder (𝓝[>] 0) (priceAt E d) = r} -
        limUnder (𝓝[>] 0) (fun z => sInf {r | ∃ d, 0 < d ∧ priceAt E d z = r}) := by
  have hlim : Tendsto (fun z => sInf {r | ∃ d, 0 < d ∧ priceAt E d z = r})
      (𝓝[>] 0) (𝓝 ((Fintype.card V:ℝ) - soft .complex E)) := by
    refine (tendsto_const_nhds.sub (envelope_tendsto .complex E)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (least_price E (le_of_lt hz)).symm
  have eq : {r | ∃ d, 0 < d ∧ limUnder (𝓝[>] 0) (priceAt E d) = r} =
      {r | ∃ d, 0 < d ∧ priceAt E d 0 = r} := by
    ext r
    refine exists_congr fun d => and_congr_right fun hd => ?_
    rw [(fixed_price E hd).limUnder_eq]
  rw [eq,hlim.limUnder_eq,least_price E le_rfl,strict]
  ring

end BoundaryDomains.Pricing
