import Statement.Inverse.Programs.PositionData
import Theoretical.Foundations.Tables.Amplification
import Theoretical.Foundations.Coefficients.FieldArithmetic

/-! # Coordinate inclusions and block-diagonal repetitions -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V W J : Type*} {d m : ℕ} {F : Coeff} {t : ℝ}
    {X : Table V d} {A : Table (V ⊕ Bool) d}

theorem times_slot (B : Square (d*m)) (i : Fin m) (x : Fin (d*m)) (a : Fin d) :
    (B * slot d i) x a = B x (finProdFinEquiv (a,i)) := by
  simp [slot,Matrix.mul_apply]

theorem slot_ext {B C : Square (d*m)} (h : ∀ i : Fin m, B*slot d i = C*slot d i) :
    B = C := by
  ext x y
  obtain ⟨⟨a,i⟩,rfl⟩ := finProdFinEquiv.surjective y
  rw [← times_slot B i x a,h,times_slot]

theorem slot_ortho (d : ℕ) (i j : Fin m) :
    (slot d i)ᴴ * slot d j = if i=j then 1 else 0 := by
  ext a b
  by_cases h : i = j
  · subst j
    simp [slot,Matrix.mul_apply,Matrix.one_apply]
  · simp [slot,Matrix.mul_apply,h]

theorem slot_self (d : ℕ) (i : Fin m) : (slot d i)ᴴ * slot d i = 1 := by
  rw [slot_ortho,ite_eq_left rfl]

theorem slot_isProjection (d : ℕ) (i : Fin m) : IsProjection (slotProjection d i) := by
  constructor
  · rw [slotProjection,conjTranspose_mul,conjTranspose_conjTranspose]
  · rw [slotProjection,Matrix.mul_assoc,← Matrix.mul_assoc _ (slot d i),slot_self,
      Matrix.one_mul]

theorem slot_sum (d m : ℕ) : (∑ i : Fin m, slotProjection d i) = 1 := by
  refine slot_ext fun i => ?_
  rw [Matrix.sum_mul,Finset.sum_eq_single i]
  · rw [slotProjection,Matrix.mul_assoc,slot_self,Matrix.mul_one,Matrix.one_mul]
  · intro j _ h
    rw [slotProjection,Matrix.mul_assoc,slot_ortho,ite_eq_right h,Matrix.mul_zero]
  · simp

theorem slot_field (F : Coeff) (d : ℕ) (i : Fin m) (x : Fin (d*m)) (a : Fin d) :
    F.admits (slot d i x a) := by
  simp only [slot,of_apply]
  split
  · exact F.one
  · exact F.zero

theorem slot_star_field (F : Coeff) (d : ℕ) (i : Fin m) (a : Fin d) (x : Fin (d*m)) :
    F.admits ((slot d i)ᴴ a x) := by
  exact Coeff.conj (slot_field F d i x a)

theorem amplified_slot (B : Square d) (i : Fin m) :
    amplify m B * slot d i = slot d i * B := by
  ext x a
  obtain ⟨⟨b,j⟩,rfl⟩ := finProdFinEquiv.surjective x
  rw [times_slot]
  change blockDiagonal (fun _ : Fin m => B) (finProdFinEquiv.symm (finProdFinEquiv (b,j)))
    (finProdFinEquiv.symm (finProdFinEquiv (a,i))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,blockDiagonal_apply]
  by_cases h : j = i
  · subst j
    simp [slot,Matrix.mul_apply,ite_mul]
  · simp [slot,Matrix.mul_apply,h,Ne.symm h]

theorem amplified_scalar (c : ℂ) (d m : ℕ) :
    amplify m (c • (1 : Square d)) = c • (1 : Square (d*m)) := by
  refine slot_ext fun i => ?_
  rw [amplified_slot,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]

theorem amplified_identity (d m : ℕ) : amplify m (1 : Square d) = 1 := by
  simpa using amplified_scalar 1 d m

end BoundaryDomains.Program
