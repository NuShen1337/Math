import Theoretical.Bounds.Volume.LogVolume
import Theoretical.Bounds.Volume.BlockProjection
import Theoretical.Bounds.Volume.MetricBounds

/-! # A rectangular column block in the inverse metric -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

theorem inverse_gram_deriv (h : HasDerivAt Y ((-(1/2):ℝ) • (J * Y t)) t)
    (hj : Jᴴ = J) :
    HasDerivAt (fun s => (Y s)ᴴ * Y s) (-((Y t)ᴴ * J * Y t)) t := by
  have hs : HasDerivAt (fun s => (Y s)ᴴ) (((-(1/2):ℝ) • (J * Y t))ᴴ) t := h.star
  have hd := hs.mul h
  rw [conjTranspose_smul,star_trivial,conjTranspose_mul,hj,Matrix.smul_mul,
    Matrix.mul_smul,← Matrix.mul_assoc,← add_smul,show (-(1/2):ℝ)+ -(1/2) = -1 by norm_num,
    neg_one_smul] at hd
  exact hd

theorem compress_deriv {g : ℝ → Square d} (h : HasDerivAt g J t)
    (B : Block ℂ d k) :
    HasDerivAt (fun s => Bᴴ * g s * B) (Bᴴ * J * B) t := by
  let L : Square d →ₗ[ℝ] Square k :=
    { toFun := fun A => Bᴴ*A*B
      map_add' := fun A C => by rw [Matrix.mul_add,Matrix.add_mul]
      map_smul' := fun a A => by rw [Matrix.mul_smul,Matrix.smul_mul];rfl }
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

theorem column_gram_deriv (h : HasDerivAt Y ((-(1/2):ℝ) • (J * Y t)) t)
    (hj : Jᴴ = J) (B : Block ℂ d k) :
    HasDerivAt (fun s => (Y s * B)ᴴ * (Y s * B))
      (-((Y t * B)ᴴ * J * (Y t * B))) t := by
  have hd := compress_deriv (inverse_gram_deriv h hj) B
  simp only [conjTranspose_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc] at hd ⊢
  exact hd

end BoundaryDomains.Bounds.Flow
