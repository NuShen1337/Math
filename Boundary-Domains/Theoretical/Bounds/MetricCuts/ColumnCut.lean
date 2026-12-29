import Theoretical.Bounds.MetricCuts.MetricTail
import Theoretical.Bounds.Volume.BlockProjection

/-! # The retained columns of a compressed inverse -/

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

theorem positive_compression (h : H.PosDef) (hb : Bᴴ*B = 1) :
    (Bᴴ*H⁻¹*B).PosDef := by
  apply h.inv.conjTranspose_mul_mul_same
  intro x y he
  have hg := congrArg Bᴴ.mulVec he
  rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hb,Matrix.one_mulVec,Matrix.one_mulVec] at hg

theorem positive_metric_block (h : H.PosDef) (hb : Bᴴ*B = 1) :
    (compressed H B).PosDef :=
  (positive_compression h hb).inv

theorem inverse_compression (h : H.PosDef) (hb : Bᴴ*B = 1) :
    (compressed H B)⁻¹ = Bᴴ*H⁻¹*B := by
  apply Matrix.inv_eq_left_inv
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (positive_compression h hb).det_pos.ne')

theorem retained_low (h : H.PosDef) (hb : Bᴴ*B = 1) {R : Block ℂ k m}
    (hr : Rᴴ*R = 1) (hp : 0 < p) (he : R*Rᴴ = spectral (positive_metric_block h hb) p) :
    (B*R)ᴴ*H⁻¹*(B*R) ≤ p⁻¹ • (1 : Square m) := by
  have hg := selected_inverse (positive_metric_block h hb) hp hr he
  rw [inverse_compression h hb] at hg
  simp only [conjTranspose_mul,Matrix.mul_assoc] at hg ⊢
  exact hg

theorem iso_mul {R : Block ℂ k m} (hb : Bᴴ*B = 1) (hr : Rᴴ*R = 1) :
    (B*R)ᴴ*(B*R) = 1 := by
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Bᴴ,hb,Matrix.mul_one,hr]

theorem keep_columns (h : H.PosDef) (hb : Bᴴ*B = 1) (w : ℝ) :
    ∃ R : Block ℂ k (height (positive_metric_block h hb) w),
        (B*R)ᴴ*(B*R) = 1 ∧
        (B*R)ᴴ*H⁻¹*(B*R) ≤ (Real.exp w)⁻¹ • (1 : Square _) := by
  obtain ⟨R,hr,he⟩ := spectral_frame (positive_metric_block h hb) w
  exact ⟨R,iso_mul hb hr,retained_low h hb hr (Real.exp_pos _) he⟩

end BoundaryDomains.Bounds.Flow
