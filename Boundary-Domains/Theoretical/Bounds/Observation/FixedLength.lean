import Theoretical.Bounds.Observation.LogDirection

/-! # Each logarithmic eigenvalue is a one-column volume -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

open Forms

theorem fixed_length (h : M.PosDef) (he : M⁻¹ = Nᴴ*N) (i : Fin d) :
    ∃ Z : Block ℂ d 1, Zᴴ*Z = 1 ∧ -volume ((N*Z)ᴴ*(N*Z)) = logList h i := by
  let U : Frame d := h.isHermitian.eigenvectorUnitary
  let Z := (U : Square d).submatrix id (fun _ : Fin 1 => i)
  have hz : Zᴴ*Z = 1 := by
    ext a b
    fin_cases a; fin_cases b
    change ((U : Square d)ᴴ * (U : Square d)) i i = _
    rw [frame_cancel,Matrix.one_apply_eq]
    rfl
  have hd : (N*(U : Square d))ᴴ * (N*(U : Square d)) =
      Matrix.diagonal (fun j => (((h.isHermitian.eigenvalues j)⁻¹:ℝ):ℂ)) := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Nᴴ N,← he,
      resolve_reciprocal h]
    unfold resolve
    change (U:Square d)ᴴ *((U:Square d)*_* (U:Square d)ᴴ)*(U:Square d) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,frame_cancel,Matrix.one_mul,
      Matrix.mul_assoc,frame_cancel,Matrix.mul_one]
  have hx : (N*Z)ᴴ*(N*Z) = (((h.isHermitian.eigenvalues i)⁻¹:ℝ):ℂ) • (1 : Square 1) := by
    ext a b
    fin_cases a; fin_cases b
    change ((N*(U : Square d))ᴴ*(N*(U : Square d))) i i = _
    rw [hd,Matrix.diagonal_apply_eq,Matrix.smul_apply]
    simp
  refine ⟨Z,hz,?_⟩
  rw [hx,volume,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,pow_one,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (h.eigenvalues_pos i)),
    Real.log_inv,neg_neg]
  rfl

end BoundaryDomains.Bounds.Flow
