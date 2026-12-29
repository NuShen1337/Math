import Statement.Bounds.LayerPrice.SliceData
import Theoretical.Bounds.Budget.CodeInverse
import Theoretical.Bounds.Budget.InertiaDimension

/-! # Uniform bound on the price of a layer -/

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

theorem price_bounds (E : V → V → Prop) (W : Frames ℂ d r) (p : ℝ) (hn : n ≤ d) :
    0 ≤ unitCost E U W p ∧ unitCost E U W p ≤ 2*d := by
  have hh : inertia E U W p ≤ d^2+n^2 := by
    simpa only [herm_dim,inertia] using! index_width (firstMap E U W) (secondMap E U W) p
  have hv : (inertia E U W p:ℝ) ≤ (d:ℝ)^2+(n:ℝ)^2 := by exact_mod_cast hh
  have hl : (n:ℝ) ≤ d := by exact_mod_cast hn
  unfold unitCost
  constructor
  · apply sub_nonneg.mpr
    exact Real.le_sqrt_of_sq_le (by simp)
  rw [sub_le_iff_le_add]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) d]

theorem price_zero (E : V → V → Prop) (W : Frames ℂ d r) (p : ℝ)
    (h : secondMap E U W = 0) : unitCost E U W p = 0 := by
  unfold unitCost inertia
  rw [index_zero _ _ _ h,Nat.cast_zero,add_zero,Real.sqrt_sq (by positivity),sub_self]

theorem price_full (E : V → V → Prop) (W : Frames ℂ d r) (p : ℝ)
    (h : U*Uᴴ = 1) : unitCost E U W p = 0 := by
  apply price_zero
  apply LinearMap.ext
  intro v
  change test E W (unpack d v - U*(Uᴴ*unpack _ v*U)*Uᴴ) = 0
  rw [← Matrix.mul_assoc U _ U,← Matrix.mul_assoc U Uᴴ,h,Matrix.one_mul,Matrix.mul_assoc,
    h,Matrix.mul_one,sub_self,map_zero]

end BoundaryDomains.Bounds.Budget
