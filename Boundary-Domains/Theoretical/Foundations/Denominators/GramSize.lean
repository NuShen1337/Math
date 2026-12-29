import Theoretical.Foundations.RankObstruction.Integral

/-! # A Gram determinant bounded by a power of the operator norm -/

noncomputable section
namespace BoundaryDomains.GridCost

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r m n b N : ℕ} {A B : Block ℂ d r} {P Q : Square d}
variable {V : Type*} {E : V → V → Prop} {η z τ : ℝ}

theorem hermitian_det (h : P.IsHermitian) : ‖P.det‖ ≤ ‖P‖^d := by
  rw [h.det_eq_prod_eigenvalues,norm_prod]
  have he (i : Fin d) : ‖(h.eigenvalues i:ℂ)‖ ≤ ‖P‖ := by
    let : Nonempty (Fin d) := ⟨i⟩
    rw [Complex.norm_real]
    exact spectrum.norm_le_norm_of_mem (h.eigenvalues_mem_spectrum_real i)
  have hh := Finset.prod_le_prod₀ (s := univ) (fun i _ => norm_nonneg _) (fun i _ => he i)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  exact hh

theorem gram_bound (A : Block ℂ d r) (h : ‖A‖ ≤ 2*(N:ℝ)) :
    ‖(Aᴴ*A).det‖ ≤ ((2*N:ℕ):ℝ)^(2*r) := by
  refine (hermitian_det (posSemidef_conjTranspose_mul_self A).1).trans ?_
  rw [l2_opNorm_conjTranspose_mul_self,← pow_two,pow_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) h _) _

end BoundaryDomains.GridCost
