import Paper.Bounds.FlowLimits.ObservationLimit
import Paper.Bounds.FlowLimits.FiniteCap

/-! # Taking a supremum before or after the large-time limit -/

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

theorem terminal_eq (hL : ∀ v, ¬E v v) : terminal E = strict .complex E := by
  have upper : ∀ x ∈ {a | ∃ v : Run E, Tendsto v.reading atTop (𝓝 a)},
      x ≤ strict .complex E := by
    rintro _ ⟨v,hv⟩
    exact (v.limit_bounded hL hv).trans (capped_le_envelope .complex E le_rfl v.order_pos)
  apply le_antisymm
  · obtain ⟨v,_⟩ := optimal_run hL zero_lt_one
    obtain ⟨a,ha⟩ := v.converges
    exact csSup_le ⟨a,v,ha⟩ upper
  refine envelope_le le_rfl fun d hd P hp => ?_
  obtain ⟨v,_,h⟩ := optimal_run hL hd
  obtain ⟨a,ha⟩ := v.converges
  have hl : optimum .complex E d 0 ≤ a := by
    apply ge_of_tendsto ha
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact h t ht
  exact hp.le_optimum.trans (hl.trans (le_csSup ⟨_,upper⟩ ⟨v,ha⟩))

theorem dynamical_gap (hL : ∀ v, ¬E v v) (hs : ∀ u v, E u v → E v u) :
    (∀ v : Run E, ∃ a : ℝ, Tendsto v.reading atTop (𝓝 a)) ∧
    (∀ n, 0 < n → Tendsto (restricted E n) atTop (𝓝 (capped .complex E n 0))) ∧
    Tendsto (best E) atTop (𝓝 (soft .complex E)) ∧
    terminal E = strict .complex E ∧
    Tendsto (fun T => best E T - terminal E) atTop (𝓝 (soft .complex E - strict .complex E)) := by
  refine ⟨Run.converges,fun _ => restricted_limit hL,best_limit hL hs,terminal_eq hL,?_⟩
  rw [terminal_eq hL]
  exact (best_limit hL hs).sub tendsto_const_nhds

end BoundaryDomains.Bounds.Flow
