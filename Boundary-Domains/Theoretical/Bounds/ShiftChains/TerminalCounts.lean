import Theoretical.Bounds.ShiftChains.ShiftIteration
import Theoretical.Bounds.ExactTests.RealCount
import Theoretical.Bounds.ExactTests.ComplexCount

/-! # A terminal support has at most as many free entries as equations -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Classical

variable {K : Type} [RCLike K] {d q : ℕ} {A B : selfAdjoint (Block K d d)}

theorem terminal_kernel (L : Block K d d →ₗ[ℝ] (Fin q → ℝ)) (ha : A.val.PosSemidef)
    (ht : ∀ B, supportStep A B → L B.val ≠ L A.val) :
    ∃ T : Block K A.val.rank A.val.rank →ₗ[ℝ] (Fin q → ℝ),
      ∀ H, H.IsHermitian → T H = 0 → H = 0 := by
  obtain ⟨F,hF⟩ := rank_factor ha
  let T : Block K A.val.rank A.val.rank →ₗ[ℝ] (Fin q → ℝ) := {
    toFun H := L (F*H*Fᴴ)
    map_add' := by intros; rw [Matrix.mul_add,Matrix.add_mul,map_add]
    map_smul' := by intros; rw [Matrix.mul_smul,Matrix.smul_mul,map_smul]; rfl }
  refine ⟨T,fun H hh hz => ?_⟩
  by_contra hn
  obtain ⟨B,hb,he⟩ := kernel_step L hF hh hn hz
  exact ht B hb he

theorem terminal_real {A : selfAdjoint (Block ℝ d d)}
    (L : Block ℝ d d →ₗ[ℝ] (Fin q → ℝ)) (ha : A.val.PosSemidef)
    (ht : ∀ B, supportStep A B → L B.val ≠ L A.val) :
    A.val.rank * (A.val.rank+1) ≤ 2*q := by
  obtain ⟨T,hT⟩ := terminal_kernel L ha ht
  simpa only [finrank_pi,Fintype.card_fin] using symmetric_count T hT

theorem terminal_complex {A : selfAdjoint (Square d)}
    (L : Square d →ₗ[ℝ] (Fin q → ℝ)) (ha : A.val.PosSemidef)
    (ht : ∀ B, supportStep A B → L B.val ≠ L A.val) :
    A.val.rank ^ 2 ≤ q := by
  obtain ⟨T,hT⟩ := terminal_kernel L ha ht
  simpa only [finrank_pi,Fintype.card_fin] using hermitian_count T hT

end BoundaryDomains.Bounds.Reduction
