import Theoretical.Inverse.Calibration.RootLength
import Theoretical.Inverse.TestGraphs.ColumnGram
import Theoretical.Inverse.Calibration.Rotations

/-! # Recovering all occupied blocks of a test together -/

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

theorem script_bound (L : J → Row V) (U : V → Frame m) (u : Trial L) (i : Axis) :
    ‖script L U u i‖ ≤ 1 := by
  by_cases hi : i ∈ trialSupport L u
  · exact unitary_bound ⟨_,supports_unitary L U _ _ hi⟩
  · rw [supports_zero L U _ _ hi,norm_zero]
    exact zero_le_one

theorem Decoded.whole_test (Y : Decoded L m) (u : Trial L) {B : Square m}
    (hb : ‖B‖ ≤ 1)
    (h : ∀ i, Near a k (Y.block u i) (script L Y.var u i * B)) :
    ∃ U : Frame m, ∀ i, Near a (23*k) (Y.block u i)
      (script L Y.var u i * normalized (trialSupport L u).card U.val) := by
  have hp := Finset.card_pos.mpr (supports_nonempty L u)
  have ht := unitary_sum _ _ (supports_unitary L Y.var u) (supports_zero L Y.var u)
  obtain ⟨U,hu⟩ := root_length (Y.gram u) (Y.bounded u) hp hb ht (script_bound L Y.var u) h
  refine ⟨U,fun i => ?_⟩
  have he := (h i).trans (hu.left (script_bound L Y.var u i))
  rwa [show k+22*k=23*k by ring] at he

theorem Decoded.stack_test (Y : Decoded L m) (u : Trial L) {U : Frame m}
    (h : ∀ i, Near a k (Y.block u i)
      (script L Y.var u i * normalized (trialSupport L u).card U.val)) :
    Near a (11*k) (Y.test u) (tracked L Y.var Y.axes u * U.val) := by
  have he := Near.sum (T := Finset.univ) (fun i _ =>
    (h i).left (frame_contraction (Y.ortho.iso i)))
  rw [Finset.card_univ,show Fintype.card Axis = 11 by rfl] at he
  change Near a _ (stack Y.axes (coord Y.axes (Y.test u))) _ at he
  rw [stack_coord Y.ortho] at he
  rw [tracked,normalized,Matrix.smul_mul,stack,Matrix.sum_mul,Finset.smul_sum]
  simp only [normalized,Matrix.mul_smul,Matrix.mul_assoc] at he ⊢
  exact he

theorem Decoded.trial_plane (Y : Decoded L m) (u : Trial L) {B : Square m}
    (hb : ‖B‖ ≤ 1)
    (h : ∀ i, Near a k (Y.block u i) (script L Y.var u i * B)) :
    Near a (506*k) (plane (Y.test u)) (plane (tracked L Y.var Y.axes u)) := by
  obtain ⟨U,hu⟩ := Y.whole_test u hb h
  have he := Y.stack_test u hu
  have ht : (tracked L Y.var Y.axes u)ᴴ * tracked L Y.var Y.axes u = 1 :=
    normalized_stack Y.ortho _ (supports_nonempty L u) _
      (supports_unitary L Y.var u) (supports_zero L Y.var u)
  have hf := he.mul he.adj (adj_bound (Y.iso u)) (contraction (frame_contraction ht)
    (unitary_bound U))
  rw [← plane_rebase (tracked L Y.var Y.axes u) U]
  rwa [show 11 * (23*k) + 11 * (23*k) = 506*k by ring] at hf

end BoundaryDomains.Compiler
