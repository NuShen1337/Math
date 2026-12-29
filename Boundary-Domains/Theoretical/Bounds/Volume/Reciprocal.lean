import Statement.Bounds.Volume.MetricPath
import Theoretical.Bounds.Flow.UnitarySet
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Reciprocity of the two matrix solutions -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable {X Y : ℝ → Square d} {J : ℝ → Square d} {t : ℝ}

theorem stationary_product (hx : HasDerivAt X ((1/2:ℝ) • (X t * J t)) t)
    (hy : HasDerivAt Y ((-(1/2):ℝ) • (J t * Y t)) t) :
    HasDerivAt (fun s => X s * Y s) 0 t := by
  have hd := hx.mul hy
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,neg_smul,add_neg_cancel] at hd
  exact hd

theorem reciprocal (h0 : X 0 = 1) (h1 : Y 0 = 1)
    (hx : ∀ s ≥ 0, HasDerivAt X ((1/2:ℝ) • (X s * J s)) s)
    (hy : ∀ s ≥ 0, HasDerivAt Y ((-(1/2):ℝ) • (J s * Y s)) s) (ht : 0 ≤ t) :
    X t * Y t = 1 := by
  have he := initially_constant (g := fun s => X s * Y s) ht
    (fun s hs => stationary_product (J := J) (hx s hs.1) (hy s hs.1))
  rwa [h0,h1,Matrix.one_mul] at he

theorem reciprocal_gram {A B : Square d} (h : A * B = 1) :
    (metric A)⁻¹ = Bᴴ * B := by
  apply Matrix.inv_eq_right_inv
  rw [metric,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,← conjTranspose_mul,
    show B*A = 1 from mul_eq_one_comm.mp h,conjTranspose_one,Matrix.one_mul,h]

end BoundaryDomains.Bounds.Flow
