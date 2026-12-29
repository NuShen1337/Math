import Theoretical.Bounds.Compression.Directions
import Mathlib.Tactic.Module

/-! # An exact rational retraction of a Stiefel frame

The parameter s is the square of half the step. Clearing both denominators
cancels the degree-two terms in s. Only continuity at zero is then needed.
-/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {m a b : ℕ}

theorem weight_star (H : Block K m a) (s : ℝ) : (weight H s)ᴴ = weight H s := by
  simp [weight]

theorem weight_unit (H : Block K m a) :
    ∀ᶠ s in 𝓝 (0 : ℝ), IsUnit (weight H s).det := by
  have hc : Continuous (weight H) := continuous_const.add (continuous_id.smul continuous_const)
  have hn : (weight H 0).det ≠ 0 := by simp [weight]
  exact ((hc.matrix_det.tendsto 0).eventually_ne hn).mono fun _ he => isUnit_iff_ne_zero.mpr he

theorem weight_limit (H : Block K m a) :
    ContinuousAt (fun s => (weight H s)⁻¹) (0 : ℝ) := by
  have hc : Continuous (weight H) := continuous_const.add (continuous_id.smul continuous_const)
  have hi : ContinuousAt Ring.inverse (weight H 0).det := by
    simp_rw [show (Ring.inverse : K → K) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (by simp [weight])
  exact (continuousAt_matrix_inv _ hi).comp hc.continuousAt

theorem variation_zero (N : Block K a b) (H : Block K m a) (J : Block K m b) :
    variation N H J 0 = changeBlock N H J := by simp [variation,weight]

theorem variation_continuous (N : Block K a b) (H : Block K m a) (J : Block K m b) :
    ContinuousAt (variation N H J) 0 := by
  have hc : Continuous (fun p : Block K a a × Block K b b =>
      p.1 * changeBlock N H J * p.2) :=
    (continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd
  have hp := hc.continuousAt.comp (x := (0:ℝ)) ((weight_limit H).prodMk_nhds (weight_limit J))
  exact hp

private theorem weight_change (N : Block K a b) (H : Block K m a) (J : Block K m b)
    (s : ℝ) :
    weight H (-s) * N * weight J (-s) + (4*s) • (Hᴴ * J) =
      weight H s * N * weight J s + s • changeBlock N H J := by
  simp only [weight,changeBlock,Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one, Matrix.mul_assoc]
  module

theorem raw_cross {A H : Block K m a} {B J : Block K m b} {s : ℝ}
    (h₁ : Aᴴ * J = 0) (h₂ : Bᴴ * H = 0) (hs : 0 ≤ s) :
    (raw A H s)ᴴ * raw B J s =
      weight H s * (Aᴴ * B) * weight J s + s • changeBlock (Aᴴ * B) H J := by
  have h₂' := congrArg Matrix.conjTranspose h₂
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] at h₂'
  rw [← weight_change]
  simp only [raw,conjTranspose_add,conjTranspose_mul,weight_star,conjTranspose_smul,
    star_trivial,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,h₁,← Matrix.mul_assoc Hᴴ B,h₂',Matrix.mul_zero,Matrix.zero_mul,
    smul_zero,add_zero,zero_add,smul_smul]
  rw [show 2*Real.sqrt s*(2*Real.sqrt s) = 4*s by nlinarith [Real.sq_sqrt hs]]

theorem move_cross {A H : Block K m a} {B J : Block K m b} {s : ℝ}
    (h₁ : Aᴴ * J = 0) (h₂ : Bᴴ * H = 0) (hs : 0 ≤ s)
    (hu : IsUnit (weight H s).det) (hv : IsUnit (weight J s).det) :
    (move A H s)ᴴ * move B J s = Aᴴ * B + s • variation (Aᴴ * B) H J s := by
  rw [move,move,conjTranspose_mul,conjTranspose_nonsing_inv, weight_star,
      Matrix.mul_assoc, ← Matrix.mul_assoc (raw A H s)ᴴ,raw_cross h₁ h₂ hs,
      Matrix.add_mul,mul_nonsing_inv_cancel_right _ _ hv,Matrix.mul_add,
      nonsing_inv_mul_cancel_left _ _ hu, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc]
  rfl

theorem move_ortho {A H : Block K m a} {s : ℝ}
    (ha : Aᴴ * A = 1) (ho : Aᴴ * H = 0) (hs : 0 ≤ s)
    (hu : IsUnit (weight H s).det) :
    (move A H s)ᴴ * move A H s = 1 := by
  have h : changeBlock (1 : Block K a a) H H = 0 := by
    rw [changeBlock, Matrix.mul_one,Matrix.one_mul]
    module
  rw [move_cross ho ho hs hu hu, ha,variation,h,Matrix.mul_zero,Matrix.zero_mul,
    smul_zero,add_zero]

end BoundaryDomains.Bounds
