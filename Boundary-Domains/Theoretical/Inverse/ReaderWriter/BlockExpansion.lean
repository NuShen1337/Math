import Statement.Inverse.ReaderWriter.QuadData

/-! # Expansion of a four by four scalar matrix in matrix units -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

open scoped Matrix

variable [Algebra ℂ R] {V : Quad R} {M N : Square 4}

theorem lift_zero (V : Quad R) : liftBlock V 0 = 0 := by
  simp [liftBlock]

theorem lift_add (V : Quad R) (M N : Square 4) :
    liftBlock V (M+N) = liftBlock V M + liftBlock V N := by
  simp only [liftBlock,Matrix.add_apply,add_smul,sum_add_distrib]

theorem lift_scale (V : Quad R) (c : ℂ) (M : Square 4) :
    liftBlock V (c • M) = c • liftBlock V M := by
  simp only [liftBlock,Matrix.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

theorem lift_sum (V : Quad R) (f : I → Square 4) (s : Finset I) :
    liftBlock V (∑ i ∈ s, f i) = ∑ i ∈ s, liftBlock V (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [lift_zero]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,lift_add,ih]

theorem lift_unit (V : Quad R) (i j : Answer) :
    liftBlock V (unit4 i j) = V i * star (V j) := by
  unfold liftBlock
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [unit4,Matrix.single_apply,index4.injective.eq_iff,ite_smul]
  · intro k _ hk
    simp [unit4,index4.injective.eq_iff,hk.symm]

end BoundaryDomains.Free
