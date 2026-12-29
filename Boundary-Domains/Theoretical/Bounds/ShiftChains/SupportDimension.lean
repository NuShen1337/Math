import Theoretical.Bounds.ExactTests.SupportReduction
import Theoretical.Bounds.ExactTests.TestBlocks

/-! # Real dimension of the self-adjoint support directions -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Classical

variable {K : Type} [RCLike K] {d q : ℕ} {A B : selfAdjoint (Block K d d)}

theorem support_retraction (K : Type) [RCLike K] (d : ℕ) :
    ∃ L : Block K d d →ₗ[ℝ] selfAdjoint (Block K d d),
      ∀ H, H.IsHermitian → L H = 0 → H = 0 := by
  let S := selfAdjoint.submodule ℝ (Block K d d)
  obtain ⟨L,hL⟩ := LinearMap.exists_extend (p := S) (LinearMap.id : S →ₗ[ℝ] S)
  refine ⟨L,fun H hh he => ?_⟩
  let x : S := ⟨H,hh.isSelfAdjoint⟩
  have hx : L H = x := LinearMap.congr_fun hL x
  exact congrArg Subtype.val (hx.symm.trans he)

theorem real_support_dimension (d : ℕ) :
    finrank ℝ (selfAdjoint (Block ℝ d d)) = d*(d+1)/2 := by
  let S := selfAdjoint.submodule ℝ (Block ℝ d d)
  let : FiniteDimensional ℝ (selfAdjoint (Block ℝ d d)) :=
    inferInstanceAs (FiniteDimensional ℝ S)
  let L := (realPart d).comp S.subtype
  have hl : Function.Injective L := by
    intro A B he
    exact Subtype.ext (read_real A.property.isHermitian B.property.isHermitian he)
  obtain ⟨T,hT⟩ := support_retraction ℝ d
  have ha := symmetric_count T hT
  have hb := LinearMap.finrank_le_finrank_of_injective hl
  change finrank ℝ (selfAdjoint (Block ℝ d d)) ≤ finrank ℝ (Sym2 (Fin d) → ℝ) at hb
  rw [finrank_pi,Sym2.card,Fintype.card_fin,Nat.choose_two_right,Nat.add_sub_cancel,
    Nat.mul_comm (d+1)] at hb
  omega

theorem complex_support_dimension (d : ℕ) :
    finrank ℝ (selfAdjoint (Square d)) = d^2 := by
  let S := selfAdjoint.submodule ℝ (Square d)
  let : FiniteDimensional ℝ (selfAdjoint (Square d)) :=
    inferInstanceAs (FiniteDimensional ℝ S)
  let L := (complexPart d).comp S.subtype
  have hl : Function.Injective L := by
    intro A B he
    exact Subtype.ext (read_complex A.property.isHermitian B.property.isHermitian he)
  obtain ⟨T,hT⟩ := support_retraction ℂ d
  have hb := LinearMap.finrank_le_finrank_of_injective hl
  change finrank ℝ (selfAdjoint (Square d)) ≤ finrank ℝ (Block ℝ d d) at hb
  simp only [Block,finrank_matrix,Fintype.card_fin,finrank_self,mul_one,← sq] at hb
  exact le_antisymm hb (hermitian_count T hT)

end BoundaryDomains.Bounds.Reduction
