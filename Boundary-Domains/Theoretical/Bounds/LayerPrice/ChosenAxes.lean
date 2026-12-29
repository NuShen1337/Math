import Statement.Bounds.LayerPrice.SliceData
import Theoretical.Foundations.Costs.SupportBasis
import Theoretical.Bounds.MetricCuts.ColumnCut
import Theoretical.Bounds.MetricCuts.LostNorm

/-! # Bases chosen as functions of the projectors alone -/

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

theorem axes_spec (h : IsProjection R) : (axes R)ᴴ*axes R=1 ∧ axes R*(axes R)ᴴ=R := by
  have he := h.basis
  unfold axes
  rw [dite_eq_left he]
  exact he.choose_spec

theorem chosen_columns (h : H.PosDef) (hb : Bᴴ*B = 1) (p w : ℝ) (hp : 0 < p) :
    let D := spectral (positive_metric_block h hb) (Real.exp (w+Real.log (1+p)))
    (B*axes D)ᴴ*(B*axes D) = 1 ∧
      ‖(1-spectral h (Real.exp w))*(B*axes D)‖^2 ≤ 1/(1+p) := by
  intro D
  have hd : IsProjection D := spectral_proj _ _
  obtain ⟨hi,he⟩ := axes_spec hd
  refine ⟨iso_mul hb hi,?_⟩
  have hh := discarded h w (Real.log (1+p)) (retained_low h hb hi (Real.exp_pos _) he)
  rwa [Real.exp_neg,Real.exp_log (by positivity),← one_div] at hh

end BoundaryDomains.Bounds.Budget
