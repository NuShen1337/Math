import Theoretical.Inverse.RewardModel.FirstSlot

/-! # The first slot has exactly the original order and no cyclic overlap -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

open Fin.NatCast

theorem slot_rank (d : ℕ) (i : Fin n) : (slotProjection d i).rank = d := by
  have ht := (slot_isProjection d i).trace_eq_rank
  rw [slotProjection,trace_mul_comm,slot_self,trace_one,Fintype.card_fin] at ht
  exact_mod_cast ht.symm

theorem no_shift [NeZero n] (d : ℕ) {j : ℕ} (hj : j ∈ (range n).erase 0) :
    let P := slotProjection d (0 : Fin n)
    P * (cycleStep d n)^j * P = 0 := by
  obtain ⟨h₀,h⟩ := mem_erase.mp hj
  have he : (0 : Fin n) ≠ (j : Fin n) := by
    intro hs
    apply h₀
    have hv := congrArg Fin.val hs.symm
    rwa [Fin.val_natCast,Nat.mod_eq_of_lt (mem_range.mp h),Fin.val_zero] at hv
  dsimp only [slotProjection]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (cycleStep d n ^ j),cycle_power,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (slot d _)ᴴ,slot_ortho,ite_eq_right he,
    Matrix.mul_zero,Matrix.zero_mul]

theorem read_slot [NeZero n] (A : Square (d*n)) (i : Fin n) :
    probe (slotProjection d (0 : Fin n)) (cycleStep d n) A i.val =
      place 0 ((slot d i)ᴴ * A * slot d i) := by
  have h : (↑i.val : Fin n) = i := Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt i.isLt])
  have he := cycle_power d n i.val
  rw [h] at he
  have ht := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul] at ht
  rw [probe,slotProjection,star_eq_conjTranspose,place]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (cycleStep d n ^ i.val),he,
    ← Matrix.mul_assoc (slot d 0)ᴴ,ht]

end BoundaryDomains.Payment
