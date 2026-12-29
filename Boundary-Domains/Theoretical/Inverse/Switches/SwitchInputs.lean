import Statement.Inverse.Switches.SwitchData
import Theoretical.Inverse.Shared.SharedEval
import Theoretical.Foundations.Coefficients.FieldArithmetic

/-! # Exact actions of the gating letter and the two disjoint tuples -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

variable {W K : Type} {X : Table V d} {T : Table W d} {U : Square d}

theorem Feasible.switch (hx : Feasible F X) (ht : Feasible F T)
    (hu : U ∈ unitary (Square d)) (he : ∀ i j, F.admits (U i j)) :
    Feasible F (switchTuple X U T) := by
  rintro (i|_|i)
  · exact hx i
  · exact ⟨hu,he⟩
  · exact ht i

theorem Feasible.switched_off (hx : Feasible F X) (ht : Feasible F T) :
    Feasible F (switchTuple X 1 T) :=
  hx.switch ht (one_mem _) ((feasible_identity (V := Unit) F d) ()).2

theorem Feasible.switched_on (hx : Feasible F X) (ht : Feasible F T) :
    Feasible F (switchTuple X (-1) T) := by
  refine hx.switch ht (by constructor <;> simp) fun i j => ?_
  exact F.neg (((feasible_identity (V := Unit) F d) ()).2 i j)

theorem Feasible.main {A : Table (Switched V W) d} (h : Feasible F A) :
    Feasible F (A ∘ Sum.inl) :=
  fun i => h (.inl i)

theorem Feasible.aux {A : Table (Switched V W) d} (h : Feasible F A) :
    Feasible F (auxiliary A) :=
  fun i => h (.inr (some i))

theorem gate_off : defect (1 : Square d) = 0 := by
  rw [defect,conjTranspose_one]
  module

theorem gate_on : defect (-1 : Square d) = 1 := by
  rw [defect,conjTranspose_neg,conjTranspose_one]
  module

theorem eval_gate (A : Table (Switched V W) d) :
    eval A gate = defect (A (.inr none)) := by rw [gate,eval_defect,eval]

theorem eval_guarded (A : Table (Switched V W) d) (f : Expr V) :
    eval A (guarded f) = eval (A ∘ Sum.inl) f * (1 - defect (A (.inr none))) := by
  simp [guarded,eval,eval_difference,eval_gate,eval_rename]

theorem eval_switched (A : Table (Switched V W) d) (g : Expr W) :
    eval A (switched g) = eval (auxiliary A) g * defect (A (.inr none)) := by
  rw [switched,eval,eval_rename,eval_gate]
  rfl

theorem eval_cross (A : Table (Switched V W) d) (i : W) :
    eval A (chargeCross i) = defect (A (.inr none)) * auxiliary A i -
      auxiliary A i * defect (A (.inr none)) := by
  simp only [chargeCross,eval_difference,eval,eval_gate,auxiliary]

theorem limiting_of_strict_zero [Fintype J] {L : J → Expr V}
    (h : best F L 0 = 0) : limiting F L = 0 := by
  refine le_antisymm (limiting_le fun t ht =>
    (best_antitone F L le_rfl ht.le).trans_eq h)
    ((best_nonneg F L 1).trans (best_le_limiting F L one_pos))

end BoundaryDomains.Program
