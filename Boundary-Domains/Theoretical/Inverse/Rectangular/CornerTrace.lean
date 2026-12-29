import Mathlib.Data.Matrix.Block
import Statement.Inverse.Comparison.SupportTests
import Theoretical.Inverse.Amplification.MatrixFactor

/-! # Diagonal corners of a matrix amplification -/

noncomputable section
namespace BoundaryDomains.RankRing

open scoped Classical

open Matrix Finset Tracial

theorem blocks_exist {I J R : Type} (X : Matrix (I ⊕ J) (I ⊕ J) R) :
    ∃ (A : Matrix I I R) (B : Matrix I J R) (C : Matrix J I R) (D : Matrix J J R),
      X = Matrix.fromBlocks A B C D :=
  ⟨_,_,_,_,(Matrix.fromBlocks_toBlocks X).symm⟩

variable {I J R : Type} [Ring R] [StarRing R] [Fintype I] [Fintype J]

theorem corner_diagonal {P : Matrix I I R} {Q : Matrix J J R} (hp : Proj P) (hq : Proj Q) :
    IsStarProjection (fromBlocks P 0 0 Q) := by
  constructor
  · change fromBlocks P 0 0 Q * fromBlocks P 0 0 Q = _
    simp [fromBlocks_multiply,hp.2,hq.2]
  · change (fromBlocks P 0 0 Q)ᴴ = _
    simp [fromBlocks_conjTranspose,hp.1,hq.1]

theorem lower_corner {X : Matrix (I ⊕ J) (I ⊕ J) R} (hx : IsStarProjection X)
    (hz : X * fromBlocks 1 0 0 0 = 0) :
    ∃ Q : Matrix J J R, Proj Q ∧ X = fromBlocks 0 0 0 Q := by
  obtain ⟨A,B,C,D,rfl⟩ := blocks_exist X
  have hs : (fromBlocks A B C D)ᴴ = fromBlocks A B C D := hx.isSelfAdjoint
  have hi : fromBlocks A B C D * fromBlocks A B C D = fromBlocks A B C D :=
    hx.isIdempotentElem
  rw [fromBlocks_multiply] at hz
  simp only [Matrix.mul_zero,Matrix.mul_one,add_zero] at hz
  obtain ⟨ha,_,hc,_⟩ := fromBlocks_inj.mp (hz.trans fromBlocks_zero.symm)
  subst A C
  rw [fromBlocks_conjTranspose,fromBlocks_inj] at hs
  have hb : B = 0 := hs.2.1.symm.trans conjTranspose_zero
  subst B
  have hi' := (fromBlocks_inj.mp ((fromBlocks_multiply _ _ _ _ _ _ _ _).symm.trans hi)).2.2.2
  exact ⟨D,⟨hs.2.2.2,by simpa using hi'⟩,rfl⟩

variable [Algebra ℂ R] {τ : R → ℂ}

theorem upper_trace (F : FiniteFactor τ) (P : Matrix I I R) (J : Type) [Fintype J] :
    (matrixTrace τ (I ⊕ J) (fromBlocks P 0 0 0)).re =
      (Fintype.card (I ⊕ J) : ℝ)⁻¹ * mtrace τ P := by
  have hz := F.normalized 0
  rw [map_zero] at hz
  rw [matrixTrace_re]
  simp [mtrace,Fintype.sum_sum_type,hz]

theorem lower_trace (F : FiniteFactor τ) (I : Type) [Fintype I] (Q : Matrix J J R) :
    (matrixTrace τ (I ⊕ J) (fromBlocks 0 0 0 Q)).re =
      (Fintype.card (I ⊕ J) : ℝ)⁻¹ * mtrace τ Q := by
  have hz := F.normalized 0
  rw [map_zero] at hz
  rw [matrixTrace_re]
  simp [mtrace,Fintype.sum_sum_type,hz]

end BoundaryDomains.RankRing
