import Theoretical.Inverse.FiberSum.DiagonalCut

/-! # Uniform spectral rounding in operator norm -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

open Forms

theorem hermitian_cut [NeZero d] {A : Square d} (ha : Aᴴ=A) :
    ∃ P : Square d, IsProjection P ∧ ‖A-P‖ ≤ 2*‖A*A-A‖ := by
  have hh : A.IsHermitian := ha
  let a := hh.eigenvalues
  let U := hh.eigenvectorUnitary
  let p (i : Fin d) : ℝ := if a i < 1/2 then 0 else 1
  have h : A = resolve U a := hh.spectral_theorem
  have hp : IsProjection (resolve U p) := by
    refine ⟨resolve_star _ _,?_⟩
    rw [resolve_mul]
    congr 1
    funext i
    unfold p
    split <;> norm_num
  choose r hr he using fun i => round_multiplier (a i)
  have hd : A-resolve U p = (A*A-A)*resolve U r := by
    rw [h,resolve_sub,resolve_mul,resolve_sub,resolve_mul]
    exact congrArg (resolve U) (funext he)
  refine ⟨_,hp,?_⟩
  rw [hd,mul_comm]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    (resolve_norm U r (by norm_num) hr) (norm_nonneg _))

end BoundaryDomains.Minimum
