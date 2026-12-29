import Paper.Bounds.Observation.TimeRate
import Paper.Bounds.Observation.BalancedRate
import Paper.Bounds.FlowLimits.ObservationLimit

/-! # Two finite-time estimates and the balanced case -/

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

theorem attained_rate (hL : ∀ v, ¬E v v) (hd : 0 < d) (hp : Fits .complex E 0 P)
    (he : score P = strict .complex E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 1 ≤ T → strict .complex E-K/Real.sqrt T ≤ corrected E T := by
  have hh : capped .complex E d 0 = strict .complex E :=
    le_antisymm (capped_le_envelope _ _ le_rfl hd)
      (he.ge.trans (hp.le_optimum.trans (optimum_le_capped _ _ le_rfl hd le_rfl)))
  obtain ⟨v,hm,hv⟩ := trial_cap hL hd
  rw [← hh]
  exact cap_rate v hm hv

theorem finite_time_estimates (hL : ∀ v, ¬E v v) (hS : ∀ u v, E u v → E v u)
    (hz : 0 < z) (hw : envelope .complex E z = soft .complex E) :
    (∀ T : ℝ, 1 ≤ T → soft .complex E ≤ unadjusted E T ∧
      unadjusted E T ≤ soft .complex E + Real.log (1+1/z)/T ∧
      corrected E T ≤ strict .complex E + delta V T) ∧
    (∀ d, 0 < d → ∀ P : Table V d, Fits .complex E 0 P → score P = strict .complex E →
      (∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 1 ≤ T → strict .complex E-K/Real.sqrt T ≤ corrected E T) ∧
      ((∀ i, mass P*P i = strict .complex E • P i) →
        ∀ T : ℝ, 1 ≤ T → strict .complex E ≤ corrected E T)) := by
  constructor
  · intro T ht
    have ht' : 0 < T := by linarith
    rw [unadjusted_eq hL ht'.le]
    exact ⟨soft_le_best hL hS ht'.le,(best_upper hL ht' hz).trans_eq (by rw [hw]),
      corrected_upper hL ht⟩
  intro d hd P hp he
  obtain ⟨A,_,ha,hs⟩ := positive_optimizer .complex hL hd (le_refl 0)
  have hh : 0 < score P := hs.trans_le (ha.le.trans
    ((optimum_le_envelope _ _ hd le_rfl).trans he.ge))
  exact ⟨attained_rate hL hd hp he,fun hb _ ht =>
    balanced_rate hp hd (rank_of_positive_score hh) he hb ht⟩

end BoundaryDomains.Bounds.Budget
