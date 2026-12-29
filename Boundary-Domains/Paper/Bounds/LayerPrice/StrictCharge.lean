import Paper.Bounds.LayerPrice.IntegratedCharge
import Theoretical.Bounds.Observation.ChargeArithmetic
import Theoretical.Bounds.Observation.TrialData
import Paper.Bounds.MetricCuts.TimeCap
import Theoretical.Bounds.Observation.IntegrateLog
import Theoretical.Bounds.Observation.InitialRank

/-! # The uniform finite-time upper estimate for a single corrected run -/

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

theorem Trial.upper (v : Trial E) (hT : 1 ≤ T) (hs : 0 ≤ s) (hs' : s ≤ Fintype.card V)
    (hc : ∀ m, 0 < m → m ≤ v.order → optimum .complex E m 0 ≤ s) :
    v.adjusted T ≤ s + delta V T := by
  have ht : 0 < T := by linarith
  have hp : 4 ≤ parameter V T := parameter_bound hT
  have hz : 0 ≤ parameter V T := by linarith
  have hm := integrated_charge v.fits v.ortho v.spans (v.positiveMetric T ht.le)
    (above_identity v.solves v.proj v.transport ht.le) hp (by positivity)
    (log_ceiling v.transport v.proj ht.le) hs hs' hc
  rw [ambient_volume v.transport ht.le v.proj v.ranks,
    column_volumes v.fits.proj v.solves v.proj v.transport ht v.ranks
      v.positive v.ortho v.spans] at hm
  have hd : v.order ≤ totalRank v.initial := v.full.ge.trans (rank_sum_initial v.initial)
  have hl := loss_small (V:=V) ht hd
  rw [adjusted,v.penalty_eq ht.le,delta]
  exact adjust_bound (by exact_mod_cast v.positive) ht (fee_nonneg ..)
    (Real.log_nonneg (le_add_of_nonneg_right hz))
    (last_le_mean v.solves v.proj ht) (hm.trans (add_le_add (add_le_add le_rfl hl) le_rfl))

end BoundaryDomains.Bounds.Budget
