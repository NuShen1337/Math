import Theoretical.Inverse.Rectangular.CornerSupports
import Theoretical.Inverse.Rectangular.SquareSupports

/-! # Normal support cuts for every rectangular matrix over a finite factor -/

noncomputable section
namespace BoundaryDomains.RankRing

open scoped Classical

open Matrix Finset Tracial

variable {I J R : Type} [Ring R] [StarRing R] [Fintype I] [Fintype J]

variable [Algebra ℂ R] {τ : R → ℂ}

theorem rectangular_support [Nonempty (I ⊕ J)] (F : FiniteFactor τ) (X : Matrix I J R) :
    ∃ P : Matrix J J R, Supports X P ∧
      ∀ ε : ℝ, 0 < ε → ∃ Y : Matrix J I R, Proj (Y*X) ∧ mtrace τ P < mtrace τ (Y*X) + ε := by
  let _ : DecidableEq (I ⊕ J) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨S,hs,hx,hk,hc⟩ := (F.amplify (I ⊕ J)).square_supports (fromBlocks 0 X 0 0)
  obtain ⟨P,hP,hS⟩ := corner_supports X hs hx hk
  refine ⟨P,hP,?_⟩
  intro ε hε
  have hn : 0 < (Fintype.card (I ⊕ J):ℝ)⁻¹ := by positivity
  obtain ⟨Z,hz,ht⟩ := hc _ (mul_pos hn hε)
  obtain ⟨Y,hy,hZ⟩ := corner_cut X hz
  rw [hS,hZ,lower_trace F,lower_trace F,← mul_add] at ht
  exact ⟨Y,hy,(mul_lt_mul_iff_right₀ hn).mp ht⟩

theorem normalSupportCuts : NormalSupportCuts := by
  intro R _ _ _ τ F I J _ _ X
  rcases isEmpty_or_nonempty (I ⊕ J) with h|h
  · let _ : IsEmpty I := Function.isEmpty (Sum.inl : I → I ⊕ J)
    let _ : IsEmpty J := Function.isEmpty (Sum.inr : J → I ⊕ J)
    refine ⟨0,⟨⟨by simp,by simp⟩,Subsingleton.elim _ _,fun Y _ => by simp⟩,?_⟩
    intro ε he
    exact ⟨0,by simp [Proj],by simpa using he⟩
  · exact rectangular_support F X

end BoundaryDomains.RankRing
