import Theoretical.Bounds.ChargedPacking.EnergyCompressed
import Theoretical.Bounds.ChargedPacking.SurvivingColumns

/-! # The number of columns lost at one vertex -/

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

theorem surviving_rank (hp : 0 < p) (hi : Uᴴ*U = 1) (hz : (Uᴴ*B)ᴴ*(Uᴴ*B) = 1)
    (hl : (B-U*(Uᴴ*B))ᴴ*(B-U*(Uᴴ*B)) ≤ (1/p) • (1 : Square k)) (hx : 0 ≤ X)
    (hu : X ≤ (p/2) • (1 : Square d)) (he : energy (compress U (X-1)) ≤ d/(2*p)) :
    (k:ℝ) ≤ (X*B).rank + 2*d/p := by
  obtain ⟨Q,hq,hk,hr⟩ := kernel_frame (X*B)
  have h := compressed_loss hi hz hq (kernel_compression hx hu hp hk hq hl)
  have ha : ((X*B).rank:ℝ) + Q.rank = k := by exact_mod_cast hr
  rw [← ha]
  apply add_le_add le_rfl
  exact h.trans ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans
    (le_of_eq (by ring)))

end BoundaryDomains.Bounds.Budget
