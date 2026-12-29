import Theoretical.Foundations.PrintedCorrection.FrameTests
import Theoretical.Foundations.Correction.ComplementLines
import Paper.Foundations.Reader.FieldExtension
import Theoretical.Foundations.Correction.ReaderSlots

/-! # Full rational answers on the four selected lines -/

noncomputable section
namespace BoundaryDomains.PrintedCorrection

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator

variable {k d n s : ℕ} {F : Coeff} {z : ℝ}

open Correction

theorem coordinate_rows (F : Coeff) (j : Arm k) :
    ∃ W : Table Vertex (k+4), Fits F edge 0 W ∧
      W ∘ block .r₁ = completed (activeLines (pick j)) ∧
      ∀ p, totalRank (W ∘ block p) = k+4 := by
  let f := pick j
  let A := activeLines f
  let Z (i) := unitCol (f i)
  have hc := active_clique (pick_injective j)
  have hb : Bases (completed A ∘ Sum.inl) Z :=
    ⟨fun _ => col_iso _,fun _ => col_line _⟩
  obtain ⟨ha,he⟩ := shift_axis (f (false,false)) (f (true,false))
  obtain ⟨W,hW,hw,hr,_⟩ := reader_extend_field (completed A) (completed_clique hc)
    (completed_full hc) (completed_field F f) hb (fun _ => col_field F _) ha he
  exact ⟨W,hW,hw,hr⟩

theorem spare_line (j : Arm k) (i : Fin k) :
    (1 - ∑ a, activeLines (pick j) a) * line (slot j (.inr i)) = line (slot j (.inr i)) := by
  rw [Matrix.sub_mul,Matrix.one_mul,Finset.sum_mul]
  have h (a : Answer) : activeLines (pick j) a * line (slot j (.inr i)) = 0 := by
    apply line_orth
    exact (slot_injective j).ne (by simp)
  simp only [h,sum_const_zero,sub_zero]

theorem spare_orthogonal {W : Table Vertex (k+4)} {j : Arm k}
    (h : Fits F edge 0 W) (he : W ∘ block .r₁ = completed (activeLines (pick j)))
    (p : Prompt) (x : Answer) (i : Fin k) :
    W (.inl (p,x)) * line (slot j (.inr i)) = 0 := by
  have hw : W (.inr 0) = 1 - ∑ a, activeLines (pick j) a := by
    have h₀ := congrFun he (.inr 0)
    simpa [block,completed] using h₀
  have hz : W (.inl (p,x)) * W (.inr 0) = 0 := by
    apply norm_le_zero_iff.mp
    exact h.edge _ _ (.inl ⟨p,.inl x,.inr 0,by simp,rfl,rfl⟩)
  have hc : W (.inr 0) * line (slot j (.inr i)) = line (slot j (.inr i)) := by
    rw [hw]
    exact spare_line j i
  rw [← hc,← Matrix.mul_assoc,hz,Matrix.zero_mul]

theorem active_rank {W : Table Vertex d}
    (hf : ∀ p, totalRank (W ∘ block p) = d) (p : Prompt) :
    (∑ a, (W (.inl (p,a))).rank) = ∑ a, (W (.inl (.r₁,a))).rank := by
  have he := (hf p).trans (hf .r₁).symm
  simp only [totalRank,Fintype.sum_sum_type,Function.comp_apply,block,add_left_inj] at he
  exact he

end BoundaryDomains.PrintedCorrection
