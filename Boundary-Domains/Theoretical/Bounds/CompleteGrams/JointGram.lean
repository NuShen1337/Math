import Theoretical.Bounds.ExactTests.TestBlocks
import Theoretical.Bounds.ExactTests.ExactGram

/-! # Full Gram matrices factor in their exact rank -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder

variable {V K : Type} [RCLike K] {s Δ d m n R : ℕ} {r : V → ℕ} {ε Φ : ℝ}

omit [RCLike K] in
theorem split_columns_back (e : (Σ v, Fin (r v)) ≃ Fin n) (Y : Block K d n) :
    columns e (splitColumns e Y) = Y := by
  ext i j
  exact congrArg (Y i) (e.apply_symm_apply j)

theorem full_gram (e : (Σ v, Fin (r v)) ≃ Fin n) (A : Block K n n) :
    (A.PosSemidef ∧ ∀ v, block K e v v A = 1) ↔
      ∃ X : Frames K A.rank r, Ortho X ∧ (columns e X)ᴴ * columns e X = A := by
  constructor
  · rintro ⟨ha,hdiag⟩
    obtain ⟨Z,hz⟩ := rank_factor ha
    have he : (Zᴴ)ᴴ * Zᴴ = A := (congrArg (· * Zᴴ) (conjTranspose_conjTranspose Z)).trans hz.symm
    refine ⟨splitColumns e Zᴴ,?_,?_⟩
    · intro v
      exact (block_split e Zᴴ v v).symm.trans ((congrArg (block K e v v) he).trans (hdiag v))
    · rw [split_columns_back]
      exact he
  · rintro ⟨X,hx,he⟩
    refine ⟨?_,fun v => ?_⟩
    · simpa only [he] using posSemidef_conjTranspose_mul_self (columns e X)
    · exact (congrArg (block K e v v) he).symm.trans ((block_columns e X v v).trans (hx v))

theorem full_gram_blocks (e : (Σ v, Fin (r v)) ≃ Fin n) {A : Block K n n}
    (ha : A.PosSemidef) (hdiag : ∀ v, block K e v v A = 1) :
    ∃ X : Frames K A.rank r, Ortho X ∧ ∀ u v, cross X (u,v) = block K e u v A := by
  obtain ⟨X,hx,he⟩ := (full_gram e A).mp ⟨ha,hdiag⟩
  refine ⟨X,hx,fun u v => ?_⟩
  exact (block_columns e X u v).symm.trans (congrArg (block K e u v) he)

theorem full_gram_minimum (e : (Σ v, Fin (r v)) ≃ Fin n) {A : Block K n n}
    (ha : A.PosSemidef) (hdiag : ∀ v, block K e v v A = 1) :
    IsLeast {m | ∃ X : Frames K m r, Ortho X ∧ (columns e X)ᴴ * columns e X = A}
      A.rank := by
  refine ⟨(full_gram e A).mp ⟨ha,hdiag⟩,?_⟩
  rintro m ⟨X,_,he⟩
  rw [← he,rank_conjTranspose_mul_self]
  simpa using rank_le_card_height (columns e X)

end BoundaryDomains.Bounds.Reduction
