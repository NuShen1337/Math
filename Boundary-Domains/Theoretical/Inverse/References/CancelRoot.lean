import Theoretical.Inverse.Calibration.WholeTest

/-! # Cancelling the right unitary without inverting an imperfect coordinate -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable {Y : Decoded L m} {u : Trial L} {r : Core L} {s : Bool}

open Forms

variable {P : Table (Node L) (11*m)}

theorem cancel_root {b : ℕ} (hb : 0 < b) (ht : b ≤ 11) (U : Frame m) {B C : Square m}
    (h : Near a k (B * normalized b U.val) (C * normalized b U.val)) :
    Near a (4*k) B C := by
  have hl : ‖(Real.sqrt b:ℂ)‖ ≤ ((4:ℕ):ℝ) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (factor_pos hb),
      Real.sqrt_le_iff]
    exact ⟨by positivity,by exact_mod_cast (show b ≤ 4^2 by omega)⟩
  have he := (scalar_cost (l := 4) h (by decide) hl).right (adj_bound (frame_cancel U))
  have h0 : (Real.sqrt b:ℂ) ≠ 0 := by exact_mod_cast (factor_pos hb).ne'
  rwa [normalized,Matrix.mul_smul,Matrix.mul_smul,smul_inv_smul₀ h0,smul_inv_smul₀ h0,
    Matrix.mul_assoc,Matrix.mul_assoc C,frame_back,Matrix.mul_one,Matrix.mul_one] at he

theorem Decoded.compare (Y : Decoded L m) (u : Trial L) {B : Square m} {i t : Axis}
    (U V : Frame m) {l : ℕ}
    (hb : ‖B‖ ≤ 1)
    (h : ∀ q, Near a k (Y.block u q) (script L Y.var u q * B))
    (hi : script L Y.var u i = 1) (ht : script L Y.var u t = V.val)
    (he : Near a l (Y.block u t) (U.val * Y.block u i)) :
    Near a (4*(23*k+l+23*k)) U.val V.val := by
  obtain ⟨D,hd⟩ := Y.whole_test u hb h
  have hx := hd i
  have hy := hd t
  rw [hi,Matrix.one_mul] at hx
  rw [ht] at hy
  have hr := ((hx.rev.left (unitary_bound U)).trans he.rev).trans hy
  exact cancel_root (Finset.card_pos.mpr (supports_nonempty L u))
    ((Finset.card_le_univ _).trans (by decide)) D hr

end BoundaryDomains.Compiler
