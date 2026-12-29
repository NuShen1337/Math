import Theoretical.Bounds.ExactTests.ReduceRank
import Theoretical.Bounds.ExactTests.RealCount
import Theoretical.Bounds.ExactTests.ComplexCount

/-! # Exact affine constraints with a small-rank feasible solution -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {d m n q : ℕ} {A B H : Block K d d}
variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem real_support (L : Block ℝ d d →ₗ[ℝ] E) {A : Block ℝ d d} (ha : A.PosSemidef) :
    ∃ B : Block ℝ d d, B.PosSemidef ∧ L B = L A ∧ B.rank ≤ A.rank ∧
      B.rank * (B.rank+1) ≤ 2 * finrank ℝ E := by
  obtain ⟨B,hb,he,hr,T,hT⟩ := minimal_support L ha
  exact ⟨B,hb,he,hr,symmetric_count T hT⟩

theorem complex_support (L : Square d →ₗ[ℝ] E) {A : Square d} (ha : A.PosSemidef) :
    ∃ B : Square d, B.PosSemidef ∧ L B = L A ∧ B.rank ≤ A.rank ∧
      B.rank^2 ≤ finrank ℝ E := by
  obtain ⟨B,hb,he,hr,T,hT⟩ := minimal_support L ha
  exact ⟨B,hb,he,hr,hermitian_count T hT⟩

theorem compress_real (L : Block ℝ n n →ₗ[ℝ] E) (X : Block ℝ d n) :
    ∃ (m : ℕ) (Y : Block ℝ m n), L (Yᴴ*Y) = L (Xᴴ*X) ∧ m ≤ X.rank ∧
      m * (m+1) ≤ 2 * finrank ℝ E := by
  obtain ⟨B,hb,he,hr,hm⟩ := real_support L (posSemidef_conjTranspose_mul_self X)
  obtain ⟨Z,hz⟩ := rank_factor hb
  rw [rank_conjTranspose_mul_self] at hr
  refine ⟨B.rank,Zᴴ,?_,hr,hm⟩
  rwa [conjTranspose_conjTranspose,← hz]

theorem compress_complex (L : Square n →ₗ[ℝ] E) (X : Block ℂ d n) :
    ∃ (m : ℕ) (Y : Block ℂ m n), L (Yᴴ*Y) = L (Xᴴ*X) ∧ m ≤ X.rank ∧
      m^2 ≤ finrank ℝ E := by
  obtain ⟨B,hb,he,hr,hm⟩ := complex_support L (posSemidef_conjTranspose_mul_self X)
  obtain ⟨Z,hz⟩ := rank_factor hb
  rw [rank_conjTranspose_mul_self] at hr
  refine ⟨B.rank,Zᴴ,?_,hr,hm⟩
  rwa [conjTranspose_conjTranspose,← hz]

end BoundaryDomains.Bounds.Reduction
