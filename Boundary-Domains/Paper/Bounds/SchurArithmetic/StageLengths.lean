import Paper.Bounds.SchurArithmetic.ArithmeticBounds
import Theoretical.Bounds.SchurResidual.ResidualBits

/-! # Bit estimates for an arbitrary upper bound on the original coordinate lengths -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable [Fintype V]

variable {L : ℕ}

theorem cleared_estimate (M : Data V) (hL : inputBits M ≤ L) :
    common M ≤ 2^clearExp (Fintype.card V) L ∧
    ∀ i j, ‖GaussianInt.toComplex (integral M i j)‖ ≤
      (2:ℝ)^entryExp (Fintype.card V) L := by
  have he : clearExp (Fintype.card V) (inputBits M) ≤ clearExp (Fintype.card V) L := by
    unfold clearExp
    gcongr
  refine ⟨(common_bound M).trans (Nat.pow_le_pow_right (by decide) he),fun i j => ?_⟩
  exact (integral_bound M i j).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (Nat.add_le_add hL he) _))

theorem minor_factorial (M : Data V) (hL : inputBits M ≤ L) {J : Type} [Fintype J]
    [DecidableEq J] (a b : J → V) :
    ‖GaussianInt.toComplex ((integral M).submatrix a b).det‖ ≤
      (Fintype.card J).factorial * (2:ℝ)^(Fintype.card J * entryExp (Fintype.card V) L) := by
  rw [RingHom.map_det]
  exact factorial_bound _ fun i j => (cleared_estimate M hL).2 (a i) (b j)

theorem stage_lengths (h : (pack M).IsHermitian) (hL : inputBits M ≤ L) (xs : List V) :
    let N := sweep M xs
    let S := stateBits (Fintype.card V) L
    inputBits N ≤ S ∧ ∀ k i j,
      (N.1 k k = 0 → work N k i j = []) ∧
      (N.1 k k ≠ 0 → List.Forall₂ Fits (work N k i j) (stageBits S) ∧
        ((work N k i j).map Trial.value).drop 8 = [(step N k).1 i j,(step N k).2 i j]) := by
  have hs := (state_bound h xs).trans (state_mono hL)
  refine ⟨hs,fun k i j => ⟨?_,?_⟩⟩
  · intro hk
    simp [work,hk]
  · intro hk
    refine ⟨work_profile (fun r s => ?_) hk i j,?_⟩
    · exact ⟨(input_width _ r s).1.trans hs,(input_width _ r s).2.trans hs⟩
    · have ht := (update_trace h xs k i j hk).1
      rw [sweep_append] at ht
      exact ht

end BoundaryDomains.Bounds.Schur
