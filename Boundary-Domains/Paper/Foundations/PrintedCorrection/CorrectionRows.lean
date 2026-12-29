import Paper.Foundations.PrintedCorrection.CoordinateRows
import Theoretical.Foundations.PrintedCorrection.CloneNumbers

/-! # Splitting the complement into the k actual filler lines -/

noncomputable section
namespace BoundaryDomains.PrintedCorrection

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator

variable {k d n s : ℕ} {F : Coeff} {z : ℝ}

open Correction

variable {Y : Arm k → Table Vertex (k+4)}

theorem put_active (he : ∀ j, Y j ∘ block .r₁ = completed (activeLines (pick j)))
    (j : Arm k) (p : Prompt) (x : Answer) :
    put Y (row j p (.inl x)) = Y j (.inl (p,x)) := by
  by_cases hp : p = .r₁
  · subst p
    rw [row_frame]
    exact (congrFun (he j) (.inl x)).symm
  rw [row,ite_eq_right hp]
  rfl

theorem put_rows (hy : ∀ j, Fits F edge 0 (Y j))
    (he : ∀ j, Y j ∘ block .r₁ = completed (activeLines (pick j)))
    (j : Arm k) (p : Prompt) (i u : Positions k) (hne : i ≠ u) :
    ‖put Y (row j p i) * put Y (row j p u)‖ ≤ 0 := by
  rcases i with x|x <;> rcases u with y|y
  · rw [put_active he,put_active he]
    exact (hy j).edge _ _ (.inl ⟨p,.inl x,.inl y,by simpa using hne,rfl,rfl⟩)
  · rw [put_active he,row,put,spare_orthogonal (hy j) (he j),norm_zero]
  · rw [put_active he,row,put,← Matrix.l2_opNorm_conjTranspose,conjTranspose_mul,
      ((hy j).proj _).hermitian,(line_proj _).hermitian,spare_orthogonal (hy j) (he j),norm_zero]
  · rw [row,row,put,put,line_orth ((slot_injective j).ne hne),norm_zero]

theorem put_fits (hy : ∀ j, Fits F edge 0 (Y j))
    (he : ∀ j, Y j ∘ block .r₁ = completed (activeLines (pick j))) :
    Fits F PrintedCorrection.tests 0 (put Y) := by
  refine ⟨?_,?_,?_⟩
  · rintro (i|⟨j,p,x⟩)
    · exact line_proj i
    · exact (hy j).proj _
  · rintro (i|⟨j,p,x⟩)
    · exact line_field F i
    · exact (hy j).coeff _
  · rintro v w (⟨i,j,h,rfl,rfl⟩|⟨j,p,x,y,h,rfl,rfl⟩|⟨j,q,r,t,w,rfl,rfl⟩)
    · rw [put,put,line_orth h,norm_zero]
    · exact put_rows hy he j p x y h
    · rw [put_active he,put_active he]
      exact (hy j).edge _ _ (.inr ⟨_,List.get_mem contacts q,r,t,w,rfl,rfl⟩)

theorem put_full (he : ∀ j, Y j ∘ block .r₁ = completed (activeLines (pick j)))
    (hf : ∀ j p, totalRank (Y j ∘ block p) = k+4)
    (j : Arm k) (p : Prompt) : panelRank (put Y) j p = k+4 := by
  have hb : panelRank (put Y) j .r₁ = k+4 := by
    rw [frame_count]
    simp [frameRank,totalRank,put,line_rank]
  refine Eq.trans ?_ hb
  simp only [panelRank,totalRank,Fintype.sum_sum_type,Function.comp_apply,put_active he]
  rw [active_rank (hf j)]
  rfl

end BoundaryDomains.PrintedCorrection
