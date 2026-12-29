import Statement.Inverse.Shared.MatchData

/-! # The carry is a bit and the last shift closes the cycle -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

open scoped Fin.CommRing

theorem bit_step {u : ℚ} (hu : 0 ≤ u) (hv : u ≤ 1) (j : ℕ) :
    u - (remainder u (j+1) - remainder u j) = 0 ∨
    u - (remainder u (j+1) - remainder u j) = 1 := by
  let z := ⌊((j:ℚ)+1)*u⌋ - ⌊(j:ℚ)*u⌋
  have he : u - (remainder u (j+1) - remainder u j) = z := by
    simp only [remainder,Int.fract,z,Nat.cast_add,Nat.cast_one,Int.cast_sub]
    ring
  have hh : (-1 : ℤ) < z ∧ z < 2 := by
    have h₁ : 0 ≤ remainder u j := Int.fract_nonneg _
    have h₂ : remainder u j < 1 := Int.fract_lt_one _
    have h₃ : 0 ≤ remainder u (j+1) := Int.fract_nonneg _
    have h₄ : remainder u (j+1) < 1 := Int.fract_lt_one _
    exact_mod_cast (show (-1 : ℚ) < z ∧ (z:ℚ) < 2 by constructor <;> linarith)
  rw [he]
  rcases (show z = 0 ∨ z = 1 by omega) with h|h <;> simp [h]

theorem carry_idempotent {u : ℚ} (hu : 0 ≤ u) (hv : u ≤ 1) (p : Sites n) :
    carry u p * carry u p = carry u p := by
  unfold carry
  dsimp only
  generalize Sum.elim _ _ _ = j
  rcases bit_step hu hv j with h | h <;> simp only [h,mul_zero,mul_one]

theorem remainder_cycle [NeZero n] {u : ℚ} (hu : ∃ k : ℤ, n*u = k) (j : Fin n) :
    remainder u (2*(j+1 : Fin n).val) = remainder u (2*j.val+1+1) := by
  obtain ⟨k,hk⟩ := hu
  by_cases h : j.val + 1 < n
  · rw [Fin.val_add_one_of_lt' h,show 2*(j.val+1) = 2*j.val+1+1 by omega]
  · have hj : j.val + 1 = n := by omega
    have he : (j+1 : Fin n).val = 0 := by
      simpa [Fin.add_def] using (show (j.val+1)%n = 0 by rw [hj,Nat.mod_self])
    rw [he,show 2*j.val+1+1 = 2*n by omega]
    simp only [remainder,mul_zero,Nat.cast_zero,zero_mul,Int.fract_zero,Nat.cast_mul,
      Nat.cast_ofNat,mul_assoc,hk]
    exact (show Int.fract ((2:ℚ)*k) = 0 by exact_mod_cast Int.fract_intCast (R := ℚ) (2*k)).symm

end BoundaryDomains.Program
