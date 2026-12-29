import Statement.Bounds.LayerPrice.SliceData
import Theoretical.Bounds.SpectralBounds.GramNormalize

/-! # Isometric normalization by the inverse square root -/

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

theorem gram_scale {G : Square k} (h : G.PosSemidef) (hu : IsUnit G.det) :
    (CFC.sqrt G)⁻¹ᴴ * G * (CFC.sqrt G)⁻¹ = 1 ∧
    (CFC.sqrt G)⁻¹ᴴ * (CFC.sqrt G)⁻¹ = G⁻¹ := by
  have he := CFC.sqrt_mul_sqrt_self G h.nonneg
  have hd : IsUnit (CFC.sqrt G).det := by
    have ha := congrArg Matrix.det he
    rw [Matrix.det_mul] at ha
    rw [← ha] at hu
    exact isUnit_of_mul_isUnit_left hu
  rw [conjTranspose_nonsing_inv,(CFC.sqrt_nonneg G).posSemidef.isHermitian.eq]
  constructor
  · calc
      _ = (CFC.sqrt G)⁻¹ * (CFC.sqrt G * CFC.sqrt G) * (CFC.sqrt G)⁻¹ := by rw [he]
      _ = _ := by
        rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hd,Matrix.one_mul,
          Matrix.mul_nonsing_inv _ hd]
  rw [← Matrix.mul_inv_rev,he]

theorem scale_gram (hu : IsUnit ((Uᴴ*B)ᴴ*(Uᴴ*B)).det) (hb : Bᴴ*B = 1) :
    (Uᴴ*natural U B)ᴴ*(Uᴴ*natural U B) = 1 ∧
    (natural U B)ᴴ*natural U B = ((Uᴴ*B)ᴴ*(Uᴴ*B))⁻¹ := by
  have h := gram_scale (posSemidef_conjTranspose_mul_self _) hu
  unfold natural
  constructor
  · rw [← Matrix.mul_assoc Uᴴ B,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (Uᴴ*B)ᴴ]
    exact h.1
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Bᴴ B,hb,Matrix.mul_one]
  exact h.2

end BoundaryDomains.Bounds.Budget
