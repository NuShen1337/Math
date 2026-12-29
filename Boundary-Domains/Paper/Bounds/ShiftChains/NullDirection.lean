import Paper.Bounds.ShiftChains.FiniteDescent
import Theoretical.Bounds.ShiftChains.SupportDimension

/-! # Every feasible shift uses a homogeneous direction of the given affine equations -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Classical

variable {K : Type} [RCLike K] {d q : ℕ} {A B : selfAdjoint (Block K d d)}

theorem null_direction (f : selfAdjoint (Block K d d) →ᵃ[ℝ] (Fin q → ℝ))
    (h : supportStep A B) (he : f B = f A) :
    ∃ (F : Block K d A.val.rank) (H : Block K A.val.rank A.val.rank) (hh : H.IsHermitian),
      A.val = F*Fᴴ ∧ F.rank = A.val.rank ∧ H ≠ 0 ∧
      IsGreatest (Set.range hh.eigenvalues) 1 ∧
      (A-B).val = F*H*Fᴴ ∧ f.linear (A-B) = 0 ∧ B.val = F*(1-H)*Fᴴ := by
  obtain ⟨F,H,hh,hF,hr,hn,ht,_,_,hb⟩ := h
  refine ⟨F,H,hh,hF,hr,hn,ht,?_,?_,hb⟩
  · change A.val - B.val = _
    rw [hb,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,← hF,sub_sub_cancel]
  · rw [map_sub,sub_eq_zero]
    exact add_right_cancel ((congrFun f.decomp A).symm.trans (he.symm.trans (congrFun f.decomp B)))

theorem real_shift_exists (f : selfAdjoint (Block ℝ d d) →ᵃ[ℝ] (Fin q → ℝ))
    (A : selfAdjoint (Block ℝ d d)) (ha : A.val.PosSemidef)
    (hq : q < A.val.rank * (A.val.rank+1) / 2) :
    ∃ B, supportStep A B ∧ f B = f A := by
  obtain ⟨L,hL⟩ := extend_affine f
  by_contra! h
  have ht : ∀ B, supportStep A B → L B.val ≠ L A.val := by
    intro B hb he
    apply h B hb
    rw [hL B,hL A,he]
  have := terminal_real L ha ht
  omega

theorem complex_shift_exists (f : selfAdjoint (Square d) →ᵃ[ℝ] (Fin q → ℝ))
    (A : selfAdjoint (Square d)) (ha : A.val.PosSemidef) (hq : q < A.val.rank ^ 2) :
    ∃ B, supportStep A B ∧ f B = f A := by
  obtain ⟨L,hL⟩ := extend_affine f
  by_contra! h
  have ht : ∀ B, supportStep A B → L B.val ≠ L A.val := by
    intro B hb he
    apply h B hb
    rw [hL B,hL A,he]
  exact hq.not_ge (terminal_complex L ha ht)

end BoundaryDomains.Bounds.Reduction
