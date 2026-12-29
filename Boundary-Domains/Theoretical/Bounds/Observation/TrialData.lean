import Statement.Bounds.LayerPrice.ChargeData
import Theoretical.Bounds.Volume.MetricBounds
import Theoretical.Bounds.Volume.VolumeDerivative
import Theoretical.Bounds.MetricCuts.ColumnCut
import Theoretical.Foundations.Costs.SupportBasis
import Theoretical.Bounds.Observation.SpreadCost

/-! # Every strict run on its span has the required coordinates -/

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

theorem prepare (u : Run E) (hu : (mass u.initial).rank = u.order) :
    ∃ v : Trial E, v.toRun = u := by
  choose W hw he using fun i => (u.fits.proj i).basis
  obtain ⟨X,Y,hx⟩ := moving_solution u.solves u.proj
  have hp (t : ℝ) (ht : 0 ≤ t) := metric_pos (hx.reciprocal t ht)
  exact ⟨⟨u,hu,W,hw,he,X,Y,hx,hp,fun t ht i => positive_metric_block (hp t ht) (hw i)⟩,rfl⟩

theorem Trial.penalty_eq (v : Trial E) (ht : 0 ≤ T) :
    v.penalty T = fee E v.W (v.positiveMetric T ht) (v.positiveBlock T ht)
        (parameter V T) (Fintype.card V*T) / (totalRank v.initial*T) := by
  unfold penalty
  simp only [max_eq_left ht,charge]

theorem Trial.penalty_nonneg (v : Trial E) (ht : 0 ≤ T) : 0 ≤ v.penalty T := by
  rw [v.penalty_eq ht]
  exact div_nonneg (fee_nonneg ..) (by positivity)

theorem parameter_bound [Nonempty V] (ht : 1 ≤ T) : 4 ≤ parameter V T := by
  have hv : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α:=V)
  have h : 1 ≤ (Fintype.card V:ℝ)^2 := one_le_pow₀ hv
  exact (by norm_num : (4:ℝ) ≤ 5*1*1).trans (by unfold parameter; gcongr)

end BoundaryDomains.Bounds.Budget
