import Theoretical.Bounds.Observation.TrialData
import Paper.Bounds.LayerPrice.PointwiseCharge
import Theoretical.Bounds.Observation.IntervalLog

/-! # A dimension-dependent charge bound for every fixed start -/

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

theorem Trial.decay (v : Trial E) (hT : 1 ≤ T) :
    v.penalty T ≤ 4*v.order*
      Real.sqrt (totalRank v.initial*(average v.initial v.path T-score v.initial)) /
        totalRank v.initial := by
  let b := Real.sqrt (totalRank v.initial*(average v.initial v.path T-score v.initial))
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ht : 0 < T := by linarith
  have hp : 0 < parameter V T := lt_of_lt_of_le (by norm_num : (0:ℝ)<4) (parameter_bound hT)
  have hv := individual_spread v.solves v.proj v.ranks v.transport v.positive v.order_pos ht
  have hs : ∀ w, w ∉ Set.Icc (T*score v.initial-T*b) (T*score v.initial+T*b) →
      atLevel E v.W (v.positiveMetric T ht.le) (v.positiveBlock T ht.le) (parameter V T) w = 0 := by
    intro w hw
    rcases lt_or_ge w (T*score v.initial-T*b) with hl|hl
    · apply at_full
      apply all_active
      intro i
      have ha := (abs_le.mp (hv i)).1
      exact hl.trans_le (by unfold b; linarith)
    have hh : T*score v.initial+T*b < w := lt_of_not_ge fun hu => hw ⟨hl,hu⟩
    apply at_empty E v.ortho _ hp w
    apply none_active
    intro i
    have ha := (abs_le.mp (hv i)).2
    exact le_trans (by unfold b; linarith) hh.le
  have h := support_fee _ _ (mul_nonneg ht.le hb) hs ((Fintype.card V:ℝ)*T)
  rw [v.penalty_eq ht.le]
  apply (div_le_div_of_nonneg_right h (by positivity)).trans
  apply le_of_eq
  unfold b
  field_simp

end BoundaryDomains.Bounds.Budget
