import Theoretical.Inverse.SignRepair.SignBasics

/-! # Reading the signed commutation rules on the eigenspaces of a Hermitian matrix -/

noncomputable section
namespace BoundaryDomains.Pauli

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

theorem coordinates (U : Frame d) (a : Fin d → ℝ) :
    U.valᴴ * resolve U a * U.val = diagonal (fun i => (a i:ℂ)) := by
  unfold resolve
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,frame_cancel,Matrix.one_mul,
    Matrix.mul_assoc,frame_cancel,Matrix.mul_one]

theorem conjugate_bound (U : Frame d) (A : Square d) : ‖U.valᴴ*A*U.val‖ ≤ ‖A‖ := by
  have hu := Gauge.unitary_bound U
  have hh : ‖U.valᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose];exact hu
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hu).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hh)))

theorem eigen_bounds (U : Frame d) (a : Fin d → ℝ) (i : Fin d) :
    |a i| ≤ ‖resolve U a‖ := by
  have h := conjugate_bound U (resolve U a)
  rw [coordinates,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (norm_nonneg _)] at h
  simpa [Real.norm_eq_abs] using h i

theorem conjugate_injective (U : Frame d) :
    Function.Injective (fun X : Square d => U.valᴴ * X * U.val) := by
  apply Function.LeftInverse.injective (g := fun Y => U.val * Y * U.valᴴ)
  intro X
  change U.val*(U.valᴴ*X*U.val)*U.valᴴ = X
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,frame_back,Matrix.one_mul,
    Matrix.mul_assoc,frame_back,Matrix.mul_one]

theorem conjugate_product (U : Frame d) (A B : Square d) :
    U.valᴴ*(A*B)*U.val = U.valᴴ*A*U.val * (U.valᴴ*B*U.val) := by
  rw [Matrix.mul_assoc (U.valᴴ*A),← Matrix.mul_assoc U.val,
    ← Matrix.mul_assoc U.val,frame_back,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem signed_coordinates (U : Frame d) (a : Fin d → ℝ) (A : Square d) (s : Bool) :
    A*resolve U a = phase s • (resolve U a*A) ↔
      ∀ i j, (U.valᴴ*A*U.val) i j ≠ 0 → (a j:ℂ) = phase s * (a i:ℂ) := by
  rw [← (conjugate_injective U).eq_iff]
  change U.valᴴ * (A*resolve U a) * U.val =
    U.valᴴ * (phase s • (resolve U a*A)) * U.val ↔ _
  rw [Matrix.mul_smul,Matrix.smul_mul,conjugate_product,conjugate_product U (resolve U a),
    coordinates]
  constructor
  · intro h i j hij
    have he := congrArg (fun X : Square d => X i j) h
    simp only [mul_diagonal,Matrix.smul_apply,smul_eq_mul,diagonal_mul] at he
    apply mul_left_cancel₀ hij
    exact he.trans (by ring)
  · intro h
    ext i j
    simp only [mul_diagonal,Matrix.smul_apply,smul_eq_mul,diagonal_mul]
    by_cases he : (U.valᴴ*A*U.val) i j = 0
    · simp [he]
    rw [h _ _ he]
    ring

end BoundaryDomains.Pauli
