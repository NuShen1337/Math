import Theoretical.Inverse.PauliPairs.SpinRelations
import Theoretical.Inverse.PauliPairs.Counting
import Theoretical.Inverse.CoupledSquares.SquareCount
import Theoretical.Inverse.CoupledSquares.Slots
import Paper.Foundations.Reader.GridRelations
import Paper.Foundations.Reader.SharedCorner
import Theoretical.Foundations.Reader.FieldQuestions

/-! # Exact models for all rows, columns and cross tests -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Forms Reader Pauli
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}
variable {F : Coeff} {i j : Fin r} {q q' : Context r} {c e : Cell} {v : Label r}

variable {X : Generators r d}

theorem square_complete (hx : ∀ i, Symmetry 1 (X i)) (h : ∀ i, FixedAt partner X i)
    (i : Fin r) : Complete 1 (square X i) := by
  have hn : (i,false) ≠ (i,true) := by simp
  exact from_symmetries (hx _) (hx _) (hx _) (hx _)
    (commute_other h hn _ _) (commute_other h hn.symm _ _)
    (commute_other h hn _ _) (commute_other h hn.symm _ _)
    (opposite h (i,false)) (opposite h (i,true))

theorem draw_res (hx : ∀ i, Symmetry 1 (X i)) (h : ∀ i, FixedAt partner X i)
    (q : Context r) : Resolution 1 (draw X q) := by
  rcases q with ⟨i,p⟩|⟨p,a,b⟩
  · exact (square_complete hx h i).at_prompt p
  have hn : low p ≠ p.1 := ne_of_lt (show low p < p.1 from p.2.isLt)
  exact joint_resolution (hx _) (hx _) (commute_other h
    (show (low p,a.1) ≠ (p.1,b.1) from fun e => hn (congrArg Prod.fst e)) _ _)

theorem draw_entries (hf : ∀ i, Entries F (X i)) (q : Context r) (a : Answer) :
    Entries F (draw X q a) := by
  rcases q with ⟨i,p⟩|⟨p,b,c⟩
  · exact field_questions (Entries.one _) (hf _) (hf _) (hf _) (hf _) p a
  exact field_joint (Entries.one _) (hf _) (hf _) a

theorem draw_corner (hx : ∀ i, Symmetry 1 (X i)) (i : Fin r) (a : Answer) :
    read (draw X) (corner i a) = atCorner X i a := by
  rcases a with ⟨s,t⟩
  cases s <;> cases t
  · exact joint_first (hx _) (atCorner X i (true,false))
  · exact joint_second (atCorner X i (true,true)) (hx _)
  · exact joint_second (atCorner X i (false,false)) (hx _)
  · exact joint_first (hx _) (atCorner X i (false,true))


set_option maxHeartbeats 700000 in
theorem draw_agrees (hx : ∀ i, Symmetry 1 (X i)) (h : ∀ i, FixedAt partner X i)
    (hv : Occurs q c v) : sign (draw X q) c = read (draw X) v := by
  rcases q with ⟨i,p⟩|⟨p,a,b⟩
  · have hg := square_complete hx h i
    cases p <;> rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|hh
    all_goals try
      simp only [third,Option.some.injEq,Prod.mk.injEq] at hh
      rcases hh with ⟨rfl,rfl⟩
    all_goals try rfl
    · exact (hg.linkA.sign_eq hg.row₁ hg.col₁).symm
    · exact (hg.linkD.sign_eq hg.row₂ hg.col₁).symm
    · exact (hg.linkG.sign_eq hg.row₃ hg.col₁).symm
    · exact (hg.linkB.sign_eq hg.row₁ hg.col₂).symm
    · exact (hg.linkE.sign_eq hg.row₂ hg.col₂).symm
    · exact (hg.linkH.sign_eq hg.row₃ hg.col₂).symm
    · exact (hg.linkC.sign_eq hg.row₁ hg.col₃).symm
    · exact (hg.linkF.sign_eq hg.row₂ hg.col₃).symm
    · exact (hg.linkI.sign_eq hg.row₃ hg.col₃).symm
  rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|hh
  · exact (joint_first (hx _) (atCorner X p.1 b)).trans (draw_corner hx (low p) a).symm
  · exact (joint_second (atCorner X (low p) a) (hx _)).trans (draw_corner hx p.1 b).symm
  · cases hh

end BoundaryDomains.Coupled
