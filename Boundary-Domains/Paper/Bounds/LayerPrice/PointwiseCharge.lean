import Theoretical.Bounds.LayerPrice.PriceSupport
import Theoretical.Bounds.LayerPrice.ChosenCuts
import Paper.Bounds.ChargedPacking.PositivePacking

/-! # The strict cost inequality at each spectral height -/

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

variable [Fintype V] {W : Frames ℂ d r}

theorem at_empty (E : V → V → Prop) (hw : Ortho W) (h : H.PosDef)
    (hp : 0 < p) (w : ℝ) (he : spectral h (Real.exp w) = 0) :
    atLevel E W h (fun i => positive_metric_block h (hw i)) p w = 0 := by
  apply price_empty
  · exact (axes_spec (spectral_proj _ _)).2.trans he
  exact fun i => (chosen_bounds h (hw i) w hp).1

theorem pointwise_charge (hw : Ortho W) (he : ∀ i j, E i j → (W i)ᴴ*W j = 0)
    (h : H.PosDef) (w : ℝ) (hp : 4 ≤ p) (hs : 0 ≤ s) (hs' : s ≤ Fintype.card V)
    (hc : ∀ m, 0 < m → m ≤ d → optimum .complex E m 0 ≤ s) :
    (∑ i, (height (positive_metric_block h (hw i)) (w+Real.log (1+p)):ℝ)) ≤
      s*((height h w:ℝ)+atLevel E W h (fun i => positive_metric_block h (hw i)) p w) +
        4*Fintype.card V*d/p := by
  let D := fun i => spectral (positive_metric_block h (hw i)) (Real.exp (w+Real.log (1+p)))
  let R := spectral h (Real.exp w)
  let U := axes R
  let Z : Frames ℂ d (fun i => (D i).rank) := fun i => natural U (W i*axes (D i))
  have hl := fun i => chosen_bounds h (hw i) w (show 0 < p by linarith)
  have hh := positive_packing (W:=Z) (E:=E) (fun i j hij => chosen_edge U (he i j hij))
    (axes_spec (spectral_proj h (Real.exp w))).1
    (fun i => (hl i).1) (fun i => (hl i).2) hp hs hs' hc
  have h1 : height h w = R.rank := (spectral_rank h _).symm
  have h2 : ∀ i, height (positive_metric_block h (hw i)) (w + Real.log (1+p)) = (D i).rank :=
    fun _ => (spectral_rank _ _).symm
  simp only [h1,h2]
  change _ ≤ s*((R.rank:ℝ)+(Real.sqrt ((R.rank:ℝ)^2+inertia E U Z p) - R.rank)) + _
  rw [add_sub_cancel]
  exact hh

end BoundaryDomains.Bounds.Budget
