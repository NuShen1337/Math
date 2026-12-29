import Theoretical.Foundations.Tables.Compactness

/-! # The column formula for orthogonal projections -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix ComplexOrder

variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable {K : Type} [RCLike K]

theorem gram_unit (B : Matrix (Fin d) ι K) (h : LinearIndependent K B.col) :
    IsUnit (Bᴴ * B).det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  have he : (Bᴴ * B).mulVecLin.ker = ⊥ := by
    rw [ker_mulVecLin_conjTranspose_mul_self, LinearMap.ker_eq_bot]
    exact mulVec_injective_iff.mpr h
  exact LinearMap.ker_eq_bot.mp he

theorem columnProjection_fix (B : Matrix (Fin d) ι K) (h : IsUnit (Bᴴ * B).det) :
    columnProjection B * B = B := by
  rw [columnProjection, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ h,
    Matrix.mul_one]

theorem columnProjection_proj (B : Matrix (Fin d) ι K) (h : IsUnit (Bᴴ * B).det) :
    IsProjection (columnProjection B) := by
  constructor
  · simp only [columnProjection, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_nonsing_inv, Matrix.mul_assoc]
  · change columnProjection B * (B * _ * Bᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, columnProjection_fix B h]
    rfl

theorem columnProjection_rank (B : Matrix (Fin d) ι K) (h : IsUnit (Bᴴ * B).det) :
    (columnProjection B).rank = Fintype.card ι := by
  have tr := (columnProjection_proj B h).trace_eq_rank
  conv_lhs at tr =>
    unfold columnProjection
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
      nonsing_inv_mul _ h, trace_one]
  exact_mod_cast tr.symm

end

/-- The column formula reproduces the original projection on a spanning
independent subfamily of its own columns. -/
theorem projection_from_cols {P : Square d} (hp : IsProjection P)
    (B : Matrix (Fin d) ι ℂ) (h : IsUnit (Bᴴ * B).det)
    (hr : B.mulVecLin.range = P.mulVecLin.range) :
    columnProjection B = P := by
  have hpB : P * B = B := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨x, hx⟩ := (show B *ᵥ Pi.single i 1 ∈ P.mulVecLin.range by
      rw [← hr]; exact ⟨_, rfl⟩)
    rw [mulVecLin_apply] at hx
    rw [← hx, mulVec_mulVec, hp.idem]
  have hPQ : P * columnProjection B = columnProjection B := by
    rw [columnProjection, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hpB]
  have hQP : columnProjection B * P = P := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨x, hx⟩ := (show P *ᵥ Pi.single i 1 ∈ B.mulVecLin.range by
      rw [hr]; exact ⟨_, rfl⟩)
    rw [mulVecLin_apply] at hx
    rw [← hx, mulVec_mulVec, columnProjection_fix B h]
  have hh := congrArg Matrix.conjTranspose hPQ
  rw [conjTranspose_mul, hp.hermitian, (columnProjection_proj B h).hermitian,
    hQP] at hh
  exact hh.symm

private theorem map_rat_inverse (A : Matrix ι ι ℚ) :
    (A⁻¹).map (Rat.castHom ℂ) = (A.map (Rat.castHom ℂ))⁻¹ := by
  let f := Rat.castHom ℂ
  have h₁ : f A.det = (A.map f).det := f.map_det A
  have h₂ : A.adjugate.map f = (A.map f).adjugate := f.map_adjugate A
  ext i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, _root_.map_mul, map_inv₀]
  rw [h₁, ← h₂, Matrix.map_apply]

theorem columnProjection_rational (A : Matrix (Fin d) ι ℚ) (i j : Fin d) :
    Coeff.rational.admits (columnProjection (A.map (Rat.castHom ℂ)) i j) := by
  let f := Rat.castHom ℂ
  have ht : Aᵀ.map f = (A.map f)ᴴ := by ext; simp [f]
  have he : (A * (Aᵀ * A)⁻¹ * Aᵀ).map f = columnProjection (A.map f) := by
    rw [Matrix.map_mul, Matrix.map_mul, map_rat_inverse, Matrix.map_mul, ht]
    rfl
  exact ⟨(A * (Aᵀ * A)⁻¹ * Aᵀ) i j, congrArg (fun M => M i j) he.symm⟩

end BoundaryDomains
