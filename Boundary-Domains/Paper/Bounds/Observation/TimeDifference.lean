import Paper.Bounds.Observation.TimeRate
import Paper.Bounds.FlowLimits.ObservationLimit
import Theoretical.Bounds.TrialLimits.AffineWindow

/-! # The gap as a difference of simultaneous optimizations -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}
open Flow Spectral
open Filter Topology

variable [Fintype V] {T : ℝ}

variable [Nonempty V]

theorem corrected_limit (hL : ∀ v, ¬E v v) :
    Tendsto (corrected E) atTop (𝓝 (strict .complex E)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨d,hd,P,hp,hs⟩ := strict_gt_iff.mp hb
    have hh := hs.trans_le (hp.le_optimum.trans (optimum_le_capped _ _ le_rfl hd le_rfl))
    obtain ⟨v,hv,he⟩ := trial_cap hL hd
    obtain ⟨K,_,hk⟩ := cap_rate v hv he
    filter_upwards [eventually_ge_atTop (1:ℝ),
      (affine_limit _ K).eventually (lt_mem_nhds hh)] with t ht hl
    exact lt_of_lt_of_le hl (hk t ht)
  intro b hb
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (delta_limit V).eventually (gt_mem_nhds (sub_pos.mpr hb))] with t ht hl
  exact lt_of_le_of_lt (corrected_upper hL ht)
    (by rw [add_comm]; exact lt_sub_iff_add_lt.mp hl)

theorem simultaneous_optimizations (hL : ∀ v, ¬E v v) (hS : ∀ u v, E u v → E v u) :
    Tendsto (fun T => unadjusted E T-corrected E T) atTop
      (𝓝 (soft .complex E-strict .complex E)) := by
  apply ((best_limit hL hS).sub (corrected_limit hL)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
  simp only [unadjusted_eq hL ht]

end BoundaryDomains.Bounds.Budget
