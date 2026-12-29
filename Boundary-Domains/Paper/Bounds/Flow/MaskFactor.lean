import Statement.Bounds.Flow.LiftData
import Paper.Bounds.Arithmetic.MaskCorrection
import Paper.Bounds.Spectra.FrameInput

/-! # A vertical correction with a scalar diagonal in every vertex block -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Spectral Reduction

variable [Fintype V]

theorem factor_mask (e : (Σ v, Fin (r v)) ≃ Fin n) {H : Square n}
    (hL : ∀ v, ¬E v v) (hs : ∀ u v, E u v → E v u) (hd : ∀ u, degree E u ≤ Δ)
    (hh : H.IsHermitian) (hz : 0 ≤ z)
    (h : ∀ v u, E v u → ‖block ℂ e v u H‖ ≤ z) :
    ∃ Y : Frames ℂ n r, (∀ v, (Y v)ᴴ * Y v = ((Δ:ℝ)*z) • (1 : Square (r v))) ∧
      ∀ v u, E v u → block ℂ e v u H + (Y v)ᴴ * Y u = 0 := by
  let J := ((Δ:ℝ)*z) • (1 : Square n) - masked E e H
  have hp : 0 ≤ J := (mask_shift e hs hd hh hz h).1
  let Z := CFC.sqrt J
  have he : Zᴴ * Z = J := by
    rw [(CFC.sqrt_nonneg J).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self J hp
  let Y := fun v => Z * insertBlock e v
  have hc (v u) : (Y v)ᴴ * Y u = block ℂ e v u J := by
    unfold Y
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Zᴴ,he,restrict_both]
  refine ⟨Y,fun v => ?_,fun v u hvu => ?_⟩
  · rw [hc]
    unfold J
    rw [map_sub,map_smul,restrict_one,masked_at,ite_eq_right (hL _),sub_zero]
  · have hn : v ≠ u := by rintro rfl;exact hL v hvu
    rw [hc]
    unfold J
    rw [map_sub,map_smul,restrict_off e hn,smul_zero,masked_at,ite_eq_left hvu,zero_sub,
      add_neg_cancel]

end BoundaryDomains.Bounds.Flow
