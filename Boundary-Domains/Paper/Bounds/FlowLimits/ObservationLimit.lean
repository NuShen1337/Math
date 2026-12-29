import Paper.Bounds.FlowLimits.LiftAtTime
import Paper.Bounds.FlowLimits.Paths
import Paper.Foundations.Resources.Limits

/-! # The best reading at any fixed time dominates the approximate endpoint -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

open Filter Topology
variable [Nonempty V]

theorem envelope_reading (hL : ∀ v, ¬E v v) (hs : ∀ u v, E u v → E v u)
    (ht : 0 ≤ T) (hz : 0 < z) :
    envelope .complex E z ≤ best E T + 4 * Fintype.card V * Real.exp (5 * Fintype.card V * T) *
      ((Fintype.card V:ℝ)*z + Real.sqrt (2*Fintype.card V*z)) := by
  refine envelope_le hz.le fun d hd P hp => ?_
  obtain ⟨S,hS,hb,hc⟩ := Spectral.positive_optimizer .complex hL hd hz.le
  obtain ⟨v,_,h⟩ := approximate_start hL hs (Spectral.degree_upper E) hd hz hS
    (rank_of_positive_score hc) ht
  exact (hp.le_optimum.trans hb.symm.le).trans (h.trans (add_le_add (v.le_best ht) le_rfl))

theorem soft_le_best (hL : ∀ v, ¬E v v) (hs : ∀ u v, E u v → E v u) (ht : 0 ≤ T) :
    soft .complex E ≤ best E T := by
  let f := fun z : ℝ =>
    best E T + 4 * Fintype.card V * Real.exp (5 * Fintype.card V * T) *
      ((Fintype.card V:ℝ)*z + Real.sqrt (2*Fintype.card V*z))
  have hf : Continuous f := by unfold f;fun_prop
  have he : Tendsto f (𝓝[>] 0) (𝓝 (best E T)) := by
    have hh : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.continuousWithinAt
    simpa [f] using hh
  refine le_of_tendsto_of_tendsto (envelope_tendsto .complex E) he ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact envelope_reading hL hs ht hz

theorem best_upper (hL : ∀ v, ¬E v v) (ht : 0 < T) (hz : 0 < z) :
    best E T ≤ envelope .complex E z + Real.log (1+1/z)/T := by
  obtain ⟨v,_⟩ := optimal_run hL zero_lt_one
  refine csSup_le ⟨_,v,rfl⟩ ?_
  rintro _ ⟨u,rfl⟩
  exact (u.upper le_rfl hz ht).trans (add_le_add
    (capped_le_envelope .complex E hz.le u.order_pos) le_rfl)

theorem best_limit (hL : ∀ v, ¬E v v) (hs : ∀ u v, E u v → E v u) :
    Tendsto (best E) atTop (𝓝 (soft .complex E)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact ha.trans_le (soft_le_best hL hs ht)
  intro a ha
  obtain ⟨_,⟨z,hz,rfl⟩,h⟩ := exists_lt_of_csInf_lt
    (show {a | ∃ z : ℝ, 0 < z ∧ envelope .complex E z = a}.Nonempty from
      ⟨_,1,zero_lt_one,rfl⟩) ha
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (remainder_tendsto (envelope .complex E z) z).eventually (gt_mem_nhds h)] with t ht he
  exact (best_upper hL ht hz).trans_lt he

end BoundaryDomains.Bounds.Flow
