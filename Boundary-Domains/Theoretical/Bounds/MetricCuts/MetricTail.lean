import Theoretical.Bounds.MetricCuts.DiagonalOrder

/-! # Two complementary inequalities for an inverse matrix at a spectral cut -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Spectral Unitary
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}

open Forms

theorem outside_le (h : H.PosDef) (hp : 0 < p) :
    1 - spectral h p ≤ p • H⁻¹ := by
  let U := h.isHermitian.eigenvectorUnitary
  rw [resolve_high h,← resolve_one U,resolve_sub,resolve_reciprocal h,
    resolve_scale,resolved_le]
  intro i
  have hi : 0 < h.isHermitian.eigenvalues i := h.eigenvalues_pos i
  split
  · rw [sub_self]
    exact mul_nonneg hp.le (inv_nonneg.mpr hi.le)
  · rw [sub_zero,← div_eq_mul_inv,le_div_iff₀ hi,one_mul]
    exact le_of_not_gt (by assumption)

theorem inside_le (h : H.PosDef) (hp : 0 < p) :
    spectral h p * H⁻¹ * spectral h p ≤ p⁻¹ • spectral h p := by
  rw [resolve_high h,resolve_reciprocal h,resolve_mul,resolve_mul,resolve_scale,
    resolved_le]
  intro i
  split
  · rw [one_mul,mul_one,mul_one]
    exact (inv_le_inv₀ (hp.trans (by assumption : p < h.isHermitian.eigenvalues i)) hp).mpr (le_of_lt (by assumption))
  · simp

theorem compress_le (h : H ≤ J) (B : Block ℂ d k) :
    Bᴴ * H * B ≤ Bᴴ * J * B := by
  have he := ((sub_nonneg.mpr h).posSemidef.conjTranspose_mul_mul_same B).nonneg
  rwa [Matrix.mul_sub,Matrix.sub_mul,sub_nonneg] at he

theorem selected_inverse (h : H.PosDef) (hp : 0 < p)
    (hu : Uᴴ*U = 1) (he : U*Uᴴ = spectral h p) :
    Uᴴ*H⁻¹*U ≤ p⁻¹ • (1 : Square n) := by
  have hi := compress_le (inside_le h hp) U
  have hl : Uᴴ * spectral h p = Uᴴ := by rw [← he,← Matrix.mul_assoc,hu,Matrix.one_mul]
  have hr : spectral h p * U = U := by rw [← he,Matrix.mul_assoc,hu,Matrix.mul_one]
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,hl,Matrix.mul_assoc _ (spectral h p),
    hr,Matrix.mul_smul,hl,Matrix.smul_mul,hu] at hi

end BoundaryDomains.Bounds.Flow
