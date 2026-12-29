import Theoretical.Inverse.Rectangular.CornerTrace
import Theoretical.Inverse.FactorComparison.ProjectionComparison

/-! # Murray–von Neumann comparison between rectangular corners -/

noncomputable section
namespace BoundaryDomains.RankRing

open scoped Classical

open Matrix Finset Tracial

variable {I J R : Type} [Ring R] [StarRing R] [Fintype I] [Fintype J]

theorem corner_isometry {P : Matrix I I R} {Q : Matrix J J R}
    {V : Matrix (I ⊕ J) (I ⊕ J) R}
    (hp : star V * V = fromBlocks P 0 0 0) (hq : fromBlocks 0 0 0 Q * V = V) :
    ∃ U : Matrix J I R, Uᴴ*U = P ∧ Q*U = U := by
  obtain ⟨A,B,C,D,rfl⟩ := blocks_exist V
  rw [fromBlocks_multiply,fromBlocks_inj] at hq
  have hA : A = 0 := by simpa using hq.1.symm
  subst A
  rw [Matrix.star_eq_conjTranspose,fromBlocks_conjTranspose,fromBlocks_multiply,
    fromBlocks_inj] at hp
  exact ⟨C,by simpa using hp.1,by simpa using hq.2.2.1⟩

variable [Algebra ℂ R] {τ : R → ℂ}

theorem rectangular_compare [Nonempty (I ⊕ J)] (F : FiniteFactor τ)
    {P : Matrix I I R} {Q : Matrix J J R}
    (hp : Proj P) (hq : Proj Q) (ht : mtrace τ P ≤ mtrace τ Q) :
    ∃ U : Matrix J I R, Uᴴ*U = P ∧ Q*U = U := by
  let _ : DecidableEq (I ⊕ J) := fun a b => Classical.propDecidable (a = b)
  have hp' := corner_diagonal hp (show Proj (0 : Matrix J J R) by simp [Proj])
  have hq' := corner_diagonal (show Proj (0 : Matrix I I R) by simp [Proj]) hq
  obtain ⟨V,hV,hw⟩ := (F.amplify (I ⊕ J)).compare_projections hp' hq' (by
    rw [upper_trace F,lower_trace F]
    exact mul_le_mul_of_nonneg_left ht (by positivity))
  exact corner_isometry hV hw

theorem factorComparison : FactorComparison := by
  intro R _ _ _ τ F I J _ _ P Q hp hq ht
  rcases isEmpty_or_nonempty (I ⊕ J) with h|h
  · let _ : IsEmpty I := Function.isEmpty (Sum.inl : I → I ⊕ J)
    exact ⟨0,Subsingleton.elim _ _,by simp⟩
  · exact rectangular_compare F hp hq ht

end BoundaryDomains.RankRing
