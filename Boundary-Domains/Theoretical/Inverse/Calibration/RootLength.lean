import Theoretical.Inverse.Calibration.Compression
import Theoretical.Inverse.Axes.AxisScale
import Statement.Inverse.Calibration.RotationData

/-! # The root block has its prescribed length after a common unitary correction -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable {Y : Decoded L m} {u : Trial L} {r : Core L} {s : Bool}

variable {X T : Axis → Square m} {B : Square m} {b : ℕ}

theorem Decoded.gram (Y : Decoded L m) (u : Trial L) :
    ∑ i, (Y.block u i)ᴴ * Y.block u i = 1 := by
  exact (coord_product Y.ortho _ _).trans (Y.iso u)

theorem Decoded.bounded (Y : Decoded L m) (u : Trial L) (i : Axis) :
    ‖Y.block u i‖ ≤ 1 := by
  exact contraction (adj_bound (Y.ortho.iso i)) (frame_contraction (Y.iso u))

theorem transport_gram (T : Axis → Square m) (B : Square m) (b : ℕ)
    (ht : ∑ i, (T i)ᴴ * T i = (b:ℂ) • (1 : Square m)) :
    ∑ i, (T i*B)ᴴ * (T i*B) = ((Real.sqrt b:ℂ) • B)ᴴ * ((Real.sqrt b:ℂ) • B) := by
  have he : star (Real.sqrt b:ℂ) * (Real.sqrt b:ℂ) = (b:ℂ) := by
    simp [← Complex.ofReal_mul,Real.mul_self_sqrt]
  calc
    _ = Bᴴ * (∑ i, (T i)ᴴ * T i) * B := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
      simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [ht,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,conjTranspose_smul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,he]

theorem root_length (hv : ∑ i, (X i)ᴴ * X i = 1) (hx : ∀ i, ‖X i‖ ≤ 1)
    (hb : 0 < b) (hB : ‖B‖ ≤ 1) (ht : ∑ i, (T i)ᴴ * T i = (b:ℂ) • (1 : Square m))
    (hn : ∀ i, ‖T i‖ ≤ 1) (he : ∀ i, Near a k (X i) (T i * B)) :
    ∃ U : Forms.Frame m, Near a (22*k) B (normalized b U.val) := by
  have hh (i : Axis) : Near a (k+k) ((T i * B)ᴴ * (T i * B)) ((X i)ᴴ * X i) :=
    (he i).rev.adj.mul (he i).rev (contraction (hn i) hB)
      (by rw [l2_opNorm_conjTranspose];exact hx i)
  have hg := Near.sum (T := Finset.univ) (fun i _ => hh i)
  rw [transport_gram _ _ b ht,hv,Finset.card_univ,show Fintype.card Axis = 11 by rfl,
    show 11 * (k+k) = 22*k by ring] at hg
  obtain ⟨U,hu⟩ := local_polar ((Real.sqrt b:ℂ) • B)
  have he' := (hu a _ hg).scale (factor_le_one hb)
  rw [inv_smul_smul₀ (by exact_mod_cast (factor_pos hb).ne' : (Real.sqrt b:ℂ) ≠ 0)] at he'
  exact ⟨U,he'⟩

end BoundaryDomains.Compiler
