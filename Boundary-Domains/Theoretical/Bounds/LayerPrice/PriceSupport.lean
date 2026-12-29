import Theoretical.Bounds.LayerPrice.PriceBound
import Theoretical.Bounds.LayerPrice.ChosenAxes
import Statement.Bounds.LayerPrice.FieldCut

/-! # No charge when the entire space or the zero subspace is selected -/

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

variable [Fintype V] {W : Frames ℂ d r} {D : ∀ i, Square (r i)}

theorem price_empty (E : V → V → Prop) (p : ℝ) (h : U*Uᴴ = 0)
    (hw : ∀ i, (Uᴴ*W i)ᴴ*(Uᴴ*W i) = 1) : unitCost E U W p = 0 := by
  have hz : ∀ i, W i = 0 := by
    intro i
    have he := hw i
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc _ U Uᴴ,h,Matrix.mul_zero,Matrix.zero_mul] at he
    exact (Matrix.mul_one (W i)).symm.trans (by rw [← he,Matrix.mul_zero])
  apply price_zero
  apply LinearMap.ext
  intro v
  ext ⟨i,j,a,b⟩
  simp [secondMap,test,hz]

theorem at_bounds (E : V → V → Prop) (W : Frames ℂ d r) (h : H.PosDef)
    (hD : ∀ i, (D i).PosDef) (p w : ℝ) :
    0 ≤ atLevel E W h hD p w ∧ atLevel E W h hD p w ≤ 2*d := by
  apply price_bounds
  simpa using (spectral h (Real.exp w)).rank_le_card_height

theorem at_full (E : V → V → Prop) (W : Frames ℂ d r) (h : H.PosDef)
    (hD : ∀ i, (D i).PosDef) (p w : ℝ) (he : spectral h (Real.exp w) = 1) :
    atLevel E W h hD p w = 0 := by
  apply price_full
  exact (axes_spec (spectral_proj _ _)).2.trans he

end BoundaryDomains.Bounds.Budget
