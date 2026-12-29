import Statement.Inverse.Construction.Definitions
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! # Rational scalar tests and complementary path blocks

The two four-dimensional halves have separate indices. This keeps the
orthogonal and symmetric block identities over the original rational field.
-/

namespace BoundaryDomains

open Matrix
open scoped Matrix

theorem rational_four_squares {q : ℚ} (h : 0 ≤ q) :
    ∃ a b c d : ℚ, a^2 + b^2 + c^2 + d^2 = q := by
  obtain ⟨a,b,c,d,hab⟩ := Nat.sum_four_squares (q.num.toNat*q.den)
  have hc : (a:ℚ)^2 + (b:ℚ)^2 + (c:ℚ)^2 + (d:ℚ)^2 = (q.num.toNat:ℚ)*q.den := by
    exact_mod_cast hab
  have hn : (q.num.toNat:ℚ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr h)
  have hd : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  refine ⟨a / (q.den:ℚ), b / (q.den:ℚ), c / (q.den:ℚ), d / (q.den:ℚ), ?_⟩
  simp only [div_pow, ← add_div, hc, hn]
  exact (show (q.num:ℚ) * q.den / (q.den:ℚ)^2 = q.num / (q.den:ℚ) by field_simp).trans
    q.num_div_den

/-- Left multiplication by a quaternion of squared norm q. -/
theorem quaternion_block {q : ℚ} (h : 0 ≤ q) :
    ∃ L : Block ℚ 4 4, L * Lᵀ = q • (1 : Block ℚ 4 4) ∧
      Lᵀ * L = q • (1 : Block ℚ 4 4) := by
  obtain ⟨a,b,c,d,rfl⟩ := rational_four_squares h
  refine ⟨!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a], ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- A rational orthogonal matrix with prescribed value of (2I-U-Uᵀ)/4. -/
theorem rational_scalar_block {s : ℚ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ U : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      (1/4:ℚ) • ((2:ℚ) • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ) - U - Uᵀ) =
        s • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ) := by
  let x := 1-2*s
  have hx : 0 ≤ 1-x^2 := by unfold x; nlinarith
  obtain ⟨L,hl,hr⟩ := quaternion_block hx
  let J := fromBlocks (0 : Block ℚ 4 4) L (-Lᵀ) (0 : Block ℚ 4 4)
  have hj : Jᵀ = -J := by simp [J,fromBlocks_transpose,fromBlocks_neg]
  have hjj : J * J = (x^2-1) • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ) := by
    rw [← fromBlocks_one,fromBlocks_smul,show x^2-1 = -(1-x^2) by ring]
    simp [J,fromBlocks_multiply,hl,hr]
    module
  let U := x • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ) + J
  have hu : Uᵀ * U = 1 := by
    simp only [U, transpose_add, transpose_smul, transpose_one,hj,
      Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,Matrix.neg_mul,hjj]
    module
  refine ⟨U,hu,mul_eq_one_comm.mp hu,?_⟩
  simp only [U, transpose_add, transpose_smul, transpose_one, hj, x]
  module

private theorem path_idempotent (x : ℚ) (L : Block ℚ 4 4)
    (hl : L * Lᵀ = (1-x^2) • (1 : Block ℚ 4 4))
    (hr : Lᵀ * L = (1-x^2) • (1 : Block ℚ 4 4)) :
    let P := (1/2:ℚ) • fromBlocks ((1+x) • (1 : Block ℚ 4 4)) L Lᵀ
      ((1-x) • (1 : Block ℚ 4 4))
    Pᵀ = P ∧ P * P = P ∧ P.trace = 4 := by
  dsimp only
  refine ⟨by simp [fromBlocks_transpose],?_,?_⟩
  · simp only [Matrix.smul_mul,Matrix.mul_smul,fromBlocks_multiply,
      Matrix.one_mul,Matrix.mul_one,hl,hr,fromBlocks_smul]
    congr 1 <;> module
  · rw [trace_smul]
    change (1/2:ℚ) * _ = 4
    simp [Matrix.trace,Fintype.sum_sum_type]
    ring

/-- The two projections on a matched pair of the path in Volume II.
Their off-diagonal entries cancel exactly, including at x = ±1. -/
theorem rational_path_blocks {x : ℚ} (hx : -1 ≤ x) (hx' : x ≤ 1) :
    ∃ P Q : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ,
      Pᵀ = P ∧ P * P = P ∧ P.trace = 4 ∧ Qᵀ = Q ∧ Q * Q = Q ∧ Q.trace = 4 ∧
      P + Q = fromBlocks ((1+x) • (1 : Block ℚ 4 4)) 0 0
        ((1-x) • (1 : Block ℚ 4 4)) := by
  obtain ⟨L,hl,hr⟩ := quaternion_block (show 0 ≤ 1-x^2 by nlinarith)
  obtain ⟨h₁,h₂,h₃⟩ := path_idempotent x L hl hr
  obtain ⟨h₄,h₅,h₆⟩ := path_idempotent x (-L) (by simpa using hl) (by simpa using hr)
  refine ⟨_,_,h₁,h₂,h₃,h₄,h₅,h₆,?_⟩
  simp only [← smul_add,fromBlocks_add,transpose_neg,add_neg_cancel,fromBlocks_smul,smul_zero]
  congr 1 <;> module

end BoundaryDomains
