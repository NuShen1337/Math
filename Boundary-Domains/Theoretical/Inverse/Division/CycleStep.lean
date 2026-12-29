import Theoretical.Inverse.Division.Slot
import Theoretical.Inverse.Division.DivisionEval

/-! # Cyclic motion through the coordinate slots -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Fin.NatCast
open scoped Matrix Matrix.Norms.L2Operator

variable {V W J : Type*} {d m : ℕ} {F : Coeff} {t : ℝ}
    {X : Table V d} {A : Table (V ⊕ Bool) d}

variable [NeZero m]

theorem cycle_slot (d : ℕ) (i : Fin m) :
    cycleStep d m * slot d i = slot d (i+1) := by
  rw [cycleStep,Matrix.sum_mul,Finset.sum_eq_single i]
  · rw [Matrix.mul_assoc,slot_self,Matrix.mul_one]
  · intro j _ hj
    rw [Matrix.mul_assoc,slot_ortho,ite_eq_right hj,Matrix.mul_zero]
  · simp

theorem reverse_cycle_slot (d : ℕ) (i : Fin m) :
    (cycleStep d m)ᴴ * slot d (i+1) = slot d i := by
  rw [cycleStep,conjTranspose_sum,Matrix.sum_mul,Finset.sum_eq_single i]
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,slot_self,Matrix.mul_one]
  · intro j _ hj
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,slot_ortho,
      ite_eq_right (fun h => hj (add_right_cancel h)),Matrix.mul_zero]
  · simp

theorem cycle_unitary (d m : ℕ) [NeZero m] : cycleStep d m ∈ unitary (Square (d*m)) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  refine slot_ext fun i => ?_
  rw [Matrix.mul_assoc,cycle_slot,star_eq_conjTranspose,reverse_cycle_slot,Matrix.one_mul]

theorem cycle_field (F : Coeff) (d m : ℕ) [NeZero m] (x y : Fin (d*m)) :
    F.admits (cycleStep d m x y) := by
  obtain ⟨K,hK⟩ := F.subfield
  rw [← hK,cycleStep,Matrix.sum_apply]
  exact K.sum_mem fun i _ => (hK _).mpr (Coeff.product
    (slot_field F d (i+1)) (slot_star_field F d i) x y)

theorem cycle_power (d m : ℕ) [NeZero m] (j : ℕ) :
    cycleStep d m ^ j * slot d (0 : Fin m) = slot d (j : Fin m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Matrix.mul_assoc,ih,cycle_slot,Nat.cast_succ]

theorem cycle_commutes (P : Square d) (m : ℕ) [NeZero m] :
    amplify m P * cycleStep d m = cycleStep d m * amplify m P := by
  refine slot_ext fun i => ?_
  rw [Matrix.mul_assoc,cycle_slot,amplified_slot,Matrix.mul_assoc,amplified_slot,
    ← Matrix.mul_assoc,cycle_slot]

theorem cycle_total (d m : ℕ) [NeZero m] :
    (∑ j ∈ Finset.range m,
      cycleStep d m ^ j * slotProjection d (0 : Fin m) * (cycleStep d m ^ j)ᴴ) = 1 := by
  rw [← Fin.sum_univ_eq_sum_range, ← slot_sum d m]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (↑i.val : Fin m) = i := Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt i.isLt])
  rw [slotProjection,← Matrix.mul_assoc,Matrix.mul_assoc,
    ← conjTranspose_mul,cycle_power,h,slotProjection]

end BoundaryDomains.Program
