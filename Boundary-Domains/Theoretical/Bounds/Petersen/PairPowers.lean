import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Theoretical.Bounds.Petersen.SingleWeights
import Statement.Bounds.Petersen.TensorData

/-! # The tensor Gram factorization and all weight parameters -/

noncomputable section
namespace BoundaryDomains.Bounds.Petersen

open Matrix Finset
open scoped Matrix Classical

variable {q l : ℕ} {i j : Fin (10^q)}

theorem tensor_integer (q : ℕ) (i j : Fin (10^q)) :
    ∃ n : ℕ, (n:ℝ) = tensor q i j := by
  exact ⟨∏ s, single (tuples 10 q i s) (tuples 10 q j s),Nat.cast_prod _ _⟩

theorem tensor_diagonal (i : Fin (10^q)) : tensor q i i = 2^q := by
  simp [tensor,diagonal]

theorem tensor_trace (q : ℕ) : (tensor q).trace = 10^q * 2^q := by
  simp [Matrix.trace,Matrix.diag_apply,tensor_diagonal]

theorem tensor_sum (i : Fin (10^q)) : ∑ j, tensor q i j = 5^q := by
  let f (s : Fin q) (b : Fin 10) := (single (tuples 10 q i s) b : ℝ)
  have h (s : Fin q) : ∑ b, f s b = 5 := by
    unfold f
    exact_mod_cast row_sum _
  change (∑ j, ∏ s, f s (tuples 10 q j s)) = _
  rw [(tuples 10 q).sum_comp (fun x => ∏ s, f s (x s)),← Fintype.prod_sum f]
  simp [h]

theorem tensor_gram (q : ℕ) : (design q)ᴴ * design q = (12^q : ℝ) • tensor q := by
  ext i j
  let f (s : Fin q) (u : Fin 16) :=
    (feature (tuples 10 q i s) u : ℝ) * (feature (tuples 10 q j s) u : ℝ)
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [design,conjTranspose_apply,of_apply,star_trivial,← prod_mul_distrib]
  rw [← Fintype.prod_sum f]
  simp [f,single_gram,prod_mul_distrib,tensor]

theorem tensor_positive (q : ℕ) : (tensor q).PosSemidef := by
  have h := (posSemidef_conjTranspose_mul_self (design q)).smul
    (show 0 ≤ ((12:ℝ)^q)⁻¹ by positivity)
  rw [tensor_gram,inv_smul_smul₀ (by positivity : (12:ℝ)^q ≠ 0)] at h
  exact h

theorem tensor_parameter (q : ℕ) :
    ((5:ℝ)/2)^q = ((10^q:ℕ):ℝ)*5^q/(tensor q).trace := by
  rw [tensor_trace,div_pow,Nat.cast_pow,Nat.cast_ofNat,mul_div_mul_left _ _ (by positivity)]

theorem tensor_support :
    0 < tensor q i j ↔ ∀ s, 0 < single (tuples 10 q i s) (tuples 10 q j s) := by
  have h : 0 ≤ tensor q i j := by
    obtain ⟨n,hn⟩ := tensor_integer q i j
    rw [← hn]
    positivity
  rw [lt_iff_le_and_ne,and_iff_right h,ne_comm]
  simp [tensor,prod_ne_zero_iff,Nat.pos_iff_ne_zero]

end BoundaryDomains.Bounds.Petersen
