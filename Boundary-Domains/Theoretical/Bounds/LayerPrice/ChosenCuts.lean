import Theoretical.Bounds.LayerPrice.NaturalTail
import Theoretical.Bounds.LayerPrice.ChosenAxes
import Statement.Bounds.LayerPrice.FieldCut

/-! # The normalized frames at each retained height -/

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

theorem chosen_bounds (h : H.PosDef) (hb : Bᴴ*B = 1) (w : ℝ) (hp : 0 < p) :
    let D := spectral (positive_metric_block h hb) (Real.exp (w+Real.log (1+p)))
    let U := axes (spectral h (Real.exp w))
    let W := natural U (B*axes D)
    (Uᴴ*W)ᴴ*(Uᴴ*W) = 1 ∧ (W-U*(Uᴴ*W))ᴴ*(W-U*(Uᴴ*W)) ≤ (1/p) • (1 : Square D.rank) := by
  have hr := spectral_proj h (Real.exp w)
  obtain ⟨hi,hl⟩ := chosen_columns h hb p w hp
  exact natural_bounds (axes_spec hr).2 hr hp hi hl

theorem chosen_edge {D : Square k} {H : Square m} {A : Block ℂ d m}
    (U : Block ℂ d n) (he : Bᴴ*A = 0) :
    (natural U (B*axes D))ᴴ*natural U (A*axes H) = 0 := by
  unfold natural
  simp only [conjTranspose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Bᴴ A,he,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_zero]

end BoundaryDomains.Bounds.Budget
