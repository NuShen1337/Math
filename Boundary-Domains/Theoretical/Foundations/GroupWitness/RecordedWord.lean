import Theoretical.Foundations.GroupWitness.RecordedTable

/-! # Feasibility of every recorded suffix and of the four powers -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

variable {T U V : Table d} {Z : Sq d} {w : Text}

theorem signed_unitary (hu : ∀ g, (T g).val ∈ unitary (Sq d) ∧
    (U g).val ∈ unitary (Sq d) ∧ (V g).val ∈ unitary (Sq d)) (s : Symbol Order) :
    (evaluate (readRoots T U V) s).val ∈ unitary (Sq d) := by
  have h : (readRoots T U V s.1.1 s.1.2).val ∈ unitary (Sq d) := by
    unfold readRoots
    split
    · exact (hu _).2.1
    split
    · exact (hu _).1
    · exact (hu _).2.2
  unfold evaluate
  dsimp only
  split
  · rw [← unitary_inverse h]
    exact ⟨by rw [Matrix.star_eq_conjTranspose,conjTranspose_conjTranspose];exact h.2,
      by rw [Matrix.star_eq_conjTranspose,conjTranspose_conjTranspose];exact h.1⟩
  · exact h

theorem tail_unitary (hu : ∀ g, (T g).val ∈ unitary (Sq d) ∧
    (U g).val ∈ unitary (Sq d) ∧ (V g).val ∈ unitary (Sq d)) (w : Text) (k : ℕ) :
    tailValue T U V w k ∈ unitary (Sq d) := by
  unfold tailValue
  induction w.drop k with
  | nil => exact (unitary _).one_mem
  | cons a u ih => exact (unitary _).mul_mem (signed_unitary hu a) ih

theorem assignment_feasible (b n : ℕ) (w : Text)
    (hu : ∀ g, (T g).val ∈ unitary (Sq d) ∧
      (U g).val ∈ unitary (Sq d) ∧ (V g).val ∈ unitary (Sq d))
    (hz : Z ∈ unitary (Sq d)) :
    Feasible .complex (assignment b n w T U V Z) := by
  intro i
  refine ⟨?_,fun _ _ => trivial⟩
  rcases i with l | i | ⟨j,k⟩
  · exact table_unitary hu l.val.1 l.val.2
  · exact (unitary _).pow_mem hz (i.val+1)
  · exact tail_unitary hu w (k.val+1)

end BoundaryDomains.RootTable
