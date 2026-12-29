import Theoretical.Bounds.ExactTests.ExactGram
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The two Hermitian parts of a complex matrix -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {d m n q : ℕ} {A B H : Block K d d}
variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem hermitian_count (T : Square m →ₗ[ℝ] E)
    (h : ∀ H, H.IsHermitian → T H = 0 → H = 0) :
    m^2 ≤ finrank ℝ E := by
  let U : Square m →ₗ[ℝ] Square m := {
    toFun X := X + Xᴴ
    map_add' := by intros; rw [conjTranspose_add]; abel
    map_smul' := by intros; rw [conjTranspose_smul,star_trivial,smul_add]; rfl }
  let V : Square m →ₗ[ℝ] Square m := {
    toFun X := Complex.I • (X-Xᴴ)
    map_add' := by intros; rw [conjTranspose_add,add_sub_add_comm,smul_add]
    map_smul' := by
      intro c X
      rw [conjTranspose_smul,star_trivial,← smul_sub,smul_comm Complex.I c]
      rfl }
  have ue (X) : U X = X + Xᴴ := rfl
  have ve (X) : V X = Complex.I • (X-Xᴴ) := rfl
  have hu (X) : (U X).IsHermitian := by
    rw [IsHermitian,ue,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
  have hv (X) : (V X).IsHermitian := by
    rw [IsHermitian,ve,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
      Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  let W := (T.comp U).prod (T.comp V)
  have hi : Function.Injective W := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro X hx
    have hU := h _ (hu X) (congrArg Prod.fst hx)
    have hV := h _ (hv X) (congrArg Prod.snd hx)
    rw [ve,smul_eq_zero] at hV
    have he := sub_eq_zero.mp (hV.resolve_left Complex.I_ne_zero)
    rw [ue,← he,← two_smul ℝ] at hU
    exact (smul_eq_zero.mp hU).resolve_left (by norm_num)
  have hc := LinearMap.finrank_le_finrank_of_injective hi
  simp [finrank_prod,finrank_matrix,Complex.finrank_real_complex] at hc
  rw [sq]
  omega

end BoundaryDomains.Bounds.Reduction
