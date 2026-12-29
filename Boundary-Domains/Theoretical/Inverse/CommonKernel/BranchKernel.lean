import Theoretical.Inverse.CommonKernel.AxisCoordinates

/-! # The negative port enforces a single directed step in either orientation -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

variable [Fintype J] (C : Columns L D d)

theorem Columns.axis_zero (i : Location L) (T : Square D) :
    C.axis i * T = 0 ↔ (C.col i)ᴴ * T = 0 := by
  rw [axis]
  constructor
  · intro h
    have e := congrArg ((C.col i)ᴴ * ·) h
    rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,norm,Matrix.one_mul,Matrix.mul_zero] at e
  · intro h
    rw [Matrix.mul_assoc,h,Matrix.mul_zero]

theorem Columns.port_zero {i j : Location L} (hij : i ≠ j) {A : Square d}
    (ha : A ∈ unitary (Square d)) (T : Square D) :
    port (C.axis i) (C.axis j) (C.bridge i j A) true * T = 0 ↔
      (C.col j)ᴴ*T = A*((C.col i)ᴴ*T) := by
  have ht : (2:ℂ)⁻¹ ≠ 0 := by norm_num
  rw [port,signed,ite_eq_left rfl,← sub_eq_add_neg,Matrix.smul_mul,smul_eq_zero,or_iff_right ht,
    sub_mul,sub_eq_zero,adjoint]
  constructor
  · intro h
    have he := congrArg ((C.col j)ᴴ * ·) h
    simp only [axis,bridge,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc] at he
    rw [← Matrix.mul_assoc (C.col j)ᴴ (C.col i),C.pair _ _ hij.symm,Matrix.zero_mul,
      zero_add,← Matrix.mul_assoc (C.col j)ᴴ (C.col j),C.norm,Matrix.one_mul,
      ← Matrix.mul_assoc (C.col j)ᴴ (C.col j),C.norm,Matrix.one_mul,
      ← Matrix.mul_assoc (C.col j)ᴴ (C.col i),C.pair _ _ hij.symm,Matrix.zero_mul,
      add_zero] at he
    exact he
  · intro h
    simp only [axis,bridge,Matrix.add_mul,Matrix.mul_assoc,h]
    rw [← Matrix.mul_assoc (star A) A,ha.1,Matrix.one_mul,add_comm]

theorem Columns.path_zero {X : Table V d} (hx : Feasible .complex X)
    (T : Square D) (t : Step L) :
    port (C.axis (src (path t))) (C.axis (dst (path t))) (C.reader X (path t)) true * T = 0 ↔
      C.atPlace T (some t) = action X t * C.atPlace T (parent t) := by
  have he : pos (fromPlace t) ≠ pos (toPlace t) := fun e => ends_ne t (Sum.inr.inj e)
  have hu := original_mem hx (signal t)
  change port (C.axis (pos (fromPlace t))) (C.axis (pos (toPlace t)))
    (C.bridge (pos (fromPlace t)) (pos (toPlace t)) (original X (signal t)))
    true * T = 0 ↔ _
  rw [port_zero _ he hu]
  unfold action atPlace toPlace fromPlace
  split
  · constructor
    · intro h
      rw [h,← Matrix.mul_assoc,hu.1,Matrix.one_mul]
    · intro h
      rw [h,← Matrix.mul_assoc,hu.2,Matrix.one_mul]
  · rfl

end BoundaryDomains.Common
