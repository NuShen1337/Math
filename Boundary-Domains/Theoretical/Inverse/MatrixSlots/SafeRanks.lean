import Statement.Inverse.MatrixSlots.PackingSlot

/-! # The integer ceiling quota in every physical dimension -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem slot_floor (n : ℕ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    ⌊(1-x)*n⌋₊ ≤ n := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  exact (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hu) (Nat.cast_nonneg n))).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg n) (by linarith))

theorem slot_quota (n : ℕ) (hk : 0 < k) (hl : l ≤ k) :
    l*n ≤ k*slotHeight ((l:ℝ)/k) n := by
  have hk' : (0:ℝ) < k := by positivity
  have hx : 0 ≤ (l:ℝ)/k := by positivity
  have hu : (l:ℝ)/k ≤ 1 := (div_le_one hk').mpr (by exact_mod_cast hl)
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [slotHeight,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (slot_floor n hx hu)]
  have h := Nat.floor_le (mul_nonneg (sub_nonneg.mpr hu) (Nat.cast_nonneg n))
  have hf : (l:ℝ)/k*k = l := div_mul_cancel₀ _ hk'.ne'
  nlinarith [mul_le_mul_of_nonneg_left h hk'.le,congrArg (fun r : ℝ => r*n) hf]

end BoundaryDomains.RankRing
