import Theoretical.Bounds.MetricCuts.ThresholdProjection
import Theoretical.Foundations.GroupActions.MetricStep
import Theoretical.Foundations.GroupActions.LogDet

/-! # Comparing forms in a common orthonormal eigenbasis -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Spectral Unitary
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}

open Forms

theorem resolved_le (U : Frame d) (a b : Fin d → ℝ) :
    resolve U a ≤ resolve U b ↔ ∀ i, a i ≤ b i := by
  rw [← sub_nonneg,resolve_sub]
  let D := Matrix.diagonal (fun i => ((b i - a i:ℝ):ℂ))
  have hd : D.PosSemidef ↔ ∀ i, a i ≤ b i := by
    unfold D
    simp
  constructor
  · intro h
    apply hd.mp
    have hh := h.posSemidef.conjTranspose_mul_mul_same (U : Square d)
    change ((U : Square d)ᴴ * ((U : Square d) * D * (U : Square d)ᴴ) *
      (U : Square d)).PosSemidef at hh
    rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,frame_cancel,Matrix.one_mul,
      Matrix.mul_assoc,frame_cancel,Matrix.mul_one] at hh
  exact fun h => ((hd.mpr h).mul_mul_conjTranspose_same (U : Square d)).nonneg

theorem resolve_high (h : H.PosDef) (p : ℝ) :
    spectral h p = resolve h.isHermitian.eigenvectorUnitary
      (fun i => if p < h.isHermitian.eigenvalues i then 1 else 0) := by
  rw [spectral,conjStarAlgAut_apply,resolve]
  simp only [apply_ite (Complex.ofReal),Complex.ofReal_one,Complex.ofReal_zero]
  rfl

theorem resolve_original (h : H.PosDef) :
    H = resolve h.isHermitian.eigenvectorUnitary h.isHermitian.eigenvalues :=
  h.isHermitian.spectral_theorem

theorem resolve_reciprocal (h : H.PosDef) :
    H⁻¹ = resolve h.isHermitian.eigenvectorUnitary (fun i => (h.isHermitian.eigenvalues i)⁻¹) := by
  have he := congrArg (fun M : Square d => M⁻¹) (resolve_original h)
  exact he.trans (resolve_inverse _ (fun i => h.eigenvalues_pos i))

end BoundaryDomains.Bounds.Flow
