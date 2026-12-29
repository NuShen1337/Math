import Statement.Foundations.MagicSquare.MagicMatrices

/-! # Binary spectral resolution of a Hermitian involution -/

noncomputable section
namespace BoundaryDomains.Magic

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {d : ℕ} {A B P Q : Square d} {a b : Bool}

theorem signed_mul (a : Bool) (A P : Square d) : withSign a A * P = withSign a (A * P) := by
  cases a <;> simp [withSign]

theorem mul_signed (a : Bool) (A P : Square d) : A * withSign a P = withSign a (A * P) := by
  cases a <;> simp [withSign]

theorem signed_twice (a b : Bool) (P : Square d) :
    withSign a (withSign b P) = withSign (a ^^ b) P := by
  cases a <;> cases b <;> simp [withSign]

theorem signed_star (a : Bool) (P : Square d) : (withSign a P)ᴴ = withSign a Pᴴ := by
  cases a <;> simp [withSign]

theorem select_star (h : Aᴴ = A) (a : Bool) : (selectSign A a)ᴴ = selectSign A a := by
  simp [selectSign,conjTranspose_smul,signed_star,h]

theorem select_sum (A : Square d) : (∑ a, selectSign A a) = 1 := by
  rw [Fintype.sum_bool]
  change (2 : ℂ)⁻¹ • (1 + -A) + (2 : ℂ)⁻¹ • (1 + A) = 1
  rw [← smul_add,add_add_add_comm,neg_add_cancel,add_zero,← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem select_eigen (h : A * A = 1) (a : Bool) :
    A * selectSign A a = withSign a (selectSign A a) := by
  unfold selectSign
  rw [Matrix.mul_smul,mul_add,mul_one,mul_signed,h]
  cases a <;> simp [withSign,add_comm,smul_neg]

theorem left_accept (h : A * P = withSign a P) : selectSign A a * P = P := by
  unfold selectSign
  rw [Matrix.smul_mul,add_mul,one_mul,signed_mul,h,signed_twice]
  have ht : withSign (a ^^ a) P = P := by cases a <;> rfl
  rw [ht,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem right_accept (h : A * P = withSign a P) (hs : Aᴴ = A) (hp : Pᴴ = P) :
    P * selectSign A a = P := by
  simpa only [conjTranspose_mul,select_star hs,hp] using congrArg Matrix.conjTranspose (left_accept h)

theorem rejects (h : A * P = withSign b P) (hne : a ≠ b) : selectSign A a * P = 0 := by
  unfold selectSign
  rw [Matrix.smul_mul,add_mul,one_mul,signed_mul,h,signed_twice]
  have ht : withSign (a ^^ b) P = -P := by cases a <;> cases b <;> first | rfl | exact (hne rfl).elim
  rw [ht,add_neg_cancel,smul_zero]

theorem select_projection (hs : Aᴴ = A) (h : A*A = 1) (a : Bool) :
    IsProjection (selectSign A a) :=
  ⟨select_star hs a,left_accept (select_eigen h a)⟩

end BoundaryDomains.Magic
