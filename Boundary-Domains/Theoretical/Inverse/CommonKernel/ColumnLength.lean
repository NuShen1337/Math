import Theoretical.Inverse.CommonKernel.AxisCoordinates

/-! # The simultaneous prefix column is a scaled isometry -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

variable [Fintype J] (C : Columns L D d)

theorem Columns.at_lift (X : Table V d) (a : Place L) :
    (C.col (pos a))ᴴ * C.lift X = runWord X a := by
  rw [lift,Matrix.mul_sum,Finset.sum_eq_single a]
  · rw [← Matrix.mul_assoc,norm,Matrix.one_mul]
  · intro b _ h
    rw [← Matrix.mul_assoc,C.pair (pos a) (pos b) (fun e => h (Sum.inr.inj e.symm)),Matrix.zero_mul]
  · simp

theorem Columns.idle_lift (X : Table V d) (i : Fin 3) :
    (C.col (.inl i))ᴴ * C.lift X = 0 := by
  rw [lift,Matrix.mul_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [← Matrix.mul_assoc,pair _ _ _ (by simp [pos]),Matrix.zero_mul]

theorem Columns.lift_length {X : Table V d} (hx : Feasible .complex X) :
    (C.lift X)ᴴ * C.lift X = (Fintype.card (Place L):ℂ) • (1:Square d) := by
  conv_lhs => lhs; rw [lift]
  rw [conjTranspose_sum,Matrix.sum_mul]
  have hu (a : Place L) :
      (C.col (pos a)*runWord X a)ᴴ * C.lift X = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,at_lift]
    exact (run_mem hx a).1
  simp only [hu,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]

theorem Columns.root_left_inverse (X : Table V d) :
    (C.col (pos (none : Place L)))ᴴ * C.lift X = 1 := by
  rw [at_lift,runWord]

theorem Columns.lift_injective (X : Table V d) : Function.Injective (C.lift X).mulVec := by
  intro x y h
  have he := congrArg (fun b => (C.col (pos (none : Place L)))ᴴ *ᵥ b) h
  simpa only [mulVec_mulVec,root_left_inverse,one_mulVec] using he

end BoundaryDomains.Common
