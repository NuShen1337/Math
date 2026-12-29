import Statement.Bounds.LocalMaps.MapData
import Theoretical.Bounds.LocalMaps.NormTriangle

/-! # Passing from one comparison map to both endpoints -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {V E : Type} [Fintype E] {l r j : E → V}
  {q : Block ℝ k 1} {W : E → Weight A}

theorem endpoint_loss (M S : Block ℝ m k) (hq : energy q = 1) :
    (len (M*q)-1)^2 ≤ 2*energy (M-S)+2*(len (S*q)-1)^2 := by
  have h := len_sub (M*q) (S*q)
  rw [← Matrix.sub_mul] at h
  have h := h.trans (len_mul _ _)
  rw [len_unit hq,mul_one] at h
  have hs := sq_le_sq.mpr (h.trans (le_abs_self _))
  rw [len_sq] at hs
  nlinarith only [hs,sq_nonneg ((len (M*q)-len (S*q))-(len (S*q)-1))]

theorem loss_transfer (M N S : Block ℝ m k) (hq : energy q = 1) :
    loss M N q ≤ 4*(energy (M-S)+energy (N-S)+(len (S*q)-1)^2) := by
  have h := pow_le_pow_left₀ (len_nonneg _) (len_tri M N S) 2
  rw [len_sq] at h
  have hd : energy (M-N) ≤ 2*energy (M-S)+2*energy (N-S) := by
    rw [← len_sq (M-S),← len_sq (N-S)]
    nlinarith only [h,sq_nonneg (len (M-S)-len (N-S))]
  unfold loss
  linarith only [hd,endpoint_loss M S hq,endpoint_loss N S hq]

end BoundaryDomains.Bounds.Local
