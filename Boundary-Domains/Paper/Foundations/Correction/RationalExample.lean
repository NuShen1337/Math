import Paper.Foundations.Correction.FrameReader
import Theoretical.Foundations.Correction.CorrectionScore

/-! # A simultaneous assignment on every branch at order k plus one -/

noncomputable section
namespace BoundaryDomains.Correction

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k d n s : ℕ} {I : Type} {F : Coeff} {z : ℝ}

theorem all_readers (F : Coeff) (hk : 4 ≤ k+1) :
    ∃ P : Table (Site k) (k+1), Fits F tests 0 P ∧
      (∀ i, (P (.inl i)).rank = 1) ∧ ∀ j p, totalRank (P ∘ atPair j ∘ block p) = k+1 := by
  choose Y hY h₀ h₁ hq using frame_reader F hk
  let P := assemblePairs Y
  have hp (j) : P ∘ atPair j = Y j := assembled_arm h₀ h₁ j
  refine ⟨P,⟨?_,?_,?_⟩,fun i => line_rank i,?_⟩
  · rintro (i|⟨j,v⟩)
    · exact line_proj i
    · exact (hY j).proj v
  · rintro (i|⟨j,v⟩)
    · exact line_field F i
    · exact (hY j).coeff v
  · rintro u v (⟨i,j,hn,rfl,rfl⟩|⟨j,a,b,h,rfl,rfl⟩)
    · change ‖line i * line j‖ ≤ 0
      rw [line_orth hn,norm_zero]
    · rw [show P (atPair j a) = Y j a from congrFun (hp j) a,
        show P (atPair j b) = Y j b from congrFun (hp j) b]
      exact (hY j).edge _ _ h
  · intro j p
    rw [← Function.comp_assoc,hp]
    exact hq j p

theorem order_witness (F : Coeff) (hk : 4 ≤ k+1) (hn : 4 ≤ n) :
    ∃ T : Table (Occ k n) (k+1), Fits F (graph k n).Adj 0 T ∧
      score T = (cap k n:ℝ) - 4 / ((k:ℝ)+1) := by
  obtain ⟨P,hp,hr,ht⟩ := all_readers F hk
  refine ⟨P ∘ label,pullback hp n,?_⟩
  have he := congrArg (Nat.cast : ℕ → ℝ) (exact_count P hn hr ht)
  push_cast at he
  unfold score
  push_cast
  rw [div_eq_iff (by positivity)]
  field_simp
  linarith

end BoundaryDomains.Correction
