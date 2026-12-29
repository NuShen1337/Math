import Theoretical.Inverse.Division.CycleStep
import Theoretical.Inverse.Programs.ProgramEval

/-! # A unitary tuple realizing all of the extra tests exactly -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V W J : Type*} {d m : ℕ} {F : Coeff} {t : ℝ}
    {X : Table V d} {A : Table (V ⊕ Bool) d}

theorem amplified_eval (m : ℕ) (X : Table V d) (f : Expr V) :
    eval (fun i => amplify m (X i)) f = amplify m (eval X f) := by
  induction f with
  | var => rfl
  | const q => exact (amplified_scalar q d m).symm
  | add f g hf hg => rw [eval,hf,hg,eval,map_add]
  | mul f g hf hg => rw [eval,hf,hg,eval,amplify_mul]
  | adj f hf => rw [eval,hf,eval,amplify_star]

theorem Feasible.amplify (m : ℕ) (hx : Feasible F X) :
    Feasible F (fun i => BoundaryDomains.amplify m (X i)) := by
  intro v
  constructor
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [star_eq_conjTranspose,← amplify_star,← amplify_mul,
      show (X v)ᴴ * X v = 1 from (Unitary.mem_iff.mp (hx v).1).1,amplified_identity]
  · intro i j
    change F.admits (blockDiagonal (fun _ : Fin m => X v) (finProdFinEquiv.symm i)
      (finProdFinEquiv.symm j))
    rw [blockDiagonal_apply]
    split
    · exact (hx v).2 _ _
    · exact F.zero

variable [NeZero m]

theorem mark_unitary (d m : ℕ) [NeZero m] : markFirst d m ∈ unitary (Square (d*m)) := by
  have hp := slot_isProjection d (0 : Fin m)
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [markFirst,star_eq_conjTranspose,conjTranspose_sub,conjTranspose_one,
    conjTranspose_add,hp.hermitian]
  simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.add_mul,
    Matrix.mul_add,hp.idem]
  abel

theorem mark_field (F : Coeff) (d m : ℕ) [NeZero m] (x y : Fin (d*m)) :
    F.admits (markFirst d m x y) := by
  have hp := Coeff.product (slot_field F d (0 : Fin m)) (slot_star_field F d 0) x y
  exact Coeff.sub (admits_one_matrix F x y) (Coeff.add hp hp)

theorem Feasible.cyclic (m : ℕ) [NeZero m] (hx : Feasible F X) :
    Feasible F (cyclicTuple m X) := by
  rintro (i|(_|_))
  · exact hx.amplify m i
  · exact ⟨cycle_unitary _ _,cycle_field _ _ _⟩
  · exact ⟨mark_unitary _ _,mark_field _ _ _⟩

theorem cycle_crossing_zero (X : Table V d) (i : V) :
    eval (cyclicTuple m X) (crossing i) = 0 := by
  rw [eval_crossing]
  exact sub_eq_zero.mpr (cycle_commutes _ _)

theorem cycle_marker (X : Table V d) :
    1 - cyclicTuple m X (.inr true) = (2:ℂ) • slotProjection d (0 : Fin m) := by
  rw [cyclicTuple,markFirst,sub_sub_cancel,two_smul]

theorem cycle_cover_zero (X : Table V d) (m : ℕ) [NeZero m] :
    eval (cyclicTuple m X) (coverTest m) = 0 := by
  rw [eval_cover,cycle_marker]
  simp only [cyclicTuple,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum,cycle_total,
    sub_self]

theorem cycle_marked_test (X : Table V d) (f : Expr V) (m : ℕ) [NeZero m] :
    eval (cyclicTuple m X ∘ Sum.inl) f * (1 - cyclicTuple m X (.inr true)) =
      (2:ℂ) • (slot d (0 : Fin m) * eval X f * (slot d (0 : Fin m))ᴴ) := by
  rw [cycle_marker,Matrix.mul_smul]
  change (2:ℂ) • (eval (fun i => amplify m (X i)) f * slotProjection d (0 : Fin m)) = _
  rw [amplified_eval,slotProjection,← Matrix.mul_assoc,amplified_slot]

end BoundaryDomains.Program
