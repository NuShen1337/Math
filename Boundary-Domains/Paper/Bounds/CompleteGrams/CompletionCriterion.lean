import Theoretical.Bounds.CompleteGrams.JointGram
import Paper.Bounds.SerialBounds.IndependentPath

/-! # Joint completion and an incompatible family of three contractions -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder

variable {V K : Type} [RCLike K] {s Δ d m n R : ℕ} {r : V → ℕ} {ε Φ : ℝ}

theorem joint_completion (e : (Σ v, Fin (r v)) ≃ Fin n)
    (T : Finset (V × V)) (M : ∀ u v, Block K (r u) (r v)) :
    (∃ A : Block K n n, A.PosSemidef ∧ (∀ v, block K e v v A = 1) ∧
      ∀ p ∈ T, block K e p.1 p.2 A = M p.1 p.2) ↔
    ∃ (d : ℕ) (X : Frames K d r), Ortho X ∧ ∀ p ∈ T, cross X p = M p.1 p.2 := by
  constructor
  · rintro ⟨A,hA,hd,hT⟩
    obtain ⟨X,hx,hb⟩ := full_gram_blocks e hA hd
    exact ⟨A.rank,X,hx,fun p hp => (hb p.1 p.2).trans (hT p hp)⟩
  · rintro ⟨d,X,hx,hT⟩
    refine ⟨_,posSemidef_conjTranspose_mul_self (columns e X),fun v => ?_,fun p hp => ?_⟩
    · rw [block_columns,hx]
    · exact (block_columns e X _ _).trans (hT p hp)

theorem no_triangle_completion (K : Type) [RCLike K]
    (e : (Σ _ : Fin 3, Fin 1) ≃ Fin n) :
    ‖(-1 : Block K 1 1)‖ = 1 ∧
    (∃ X Y : Block K 1 1, Xᴴ*X = 1 ∧ Yᴴ*Y = 1 ∧ Xᴴ*Y = -1) ∧
    ¬ ∃ A : Block K n n, A.PosSemidef ∧ (∀ i, block K (r := fun _ => 1) e i i A = 1) ∧
      block K (r := fun _ => 1) e 0 1 A = -1 ∧
      block K (r := fun _ => 1) e 1 2 A = -1 ∧
      block K (r := fun _ => 1) e 0 2 A = -1 := by
  refine ⟨by simp,(Bag.triangle_inconsistent K 1).1,?_⟩
  rintro ⟨A,hA,hd,h₁,h₂,h₃⟩
  obtain ⟨X,hx,h⟩ := full_gram_blocks (r := fun _ => 1) e hA hd
  exact (Bag.triangle_inconsistent K A.rank).2
    ⟨X 0,X 1,X 2,hx 0,hx 1,hx 2,(h 0 1).trans h₁,(h 1 2).trans h₂,(h 0 2).trans h₃⟩

end BoundaryDomains.Bounds.Reduction
