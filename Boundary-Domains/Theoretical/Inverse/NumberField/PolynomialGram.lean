import Theoretical.Inverse.NumberField.RealEval
import Theoretical.Inverse.NumberField.RationalSpectrum

/-! # An exact rational identity for the Gram matrix, including the zero eigenspace -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

theorem spectral_annihilator (h : M.IsHermitian) {p : ℚ[X]}
    (hp : ∀ i, aeval (h.eigenvalues i) p = 0) : aeval M p = 0 := by
  let D := diagonal (fun i => (h.eigenvalues i : ℂ))
  let e := (Unitary.conjStarAlgAut ℂ (Square d) h.eigenvectorUnitary).toAlgEquiv.toAlgHom.restrictScalars ℚ
  have he : M = e D := h.spectral_theorem
  have hd : aeval D p = 0 := by simp [D,diagonal_eval,hp]
  exact (congrArg (fun A : Square d => aeval A p) he).trans
    ((aeval_algHom_apply e D p).trans (by rw [hd,map_zero]))

theorem four_gram_squares (siegel : SiegelFourSquares) (hd : 0 < d)
    (hF : F = .rational ∨ F = .gaussian) (hc : Entries F C) (hn : ‖C‖ ≤ 1)
    (hm : M = Cᴴ * C) :
    ∃ H : Fin 4 → Square d, (∀ i, Entries F (H i)) ∧ (∀ i, (H i).IsHermitian) ∧
      (∀ i, M * H i = H i * M) ∧ (∀ i j, H i * H j = H j * H i) ∧
      M*M*(1+H 0*H 0+H 1*H 1+H 2*H 2+H 3*H 3) = M := by
  subst M
  have h := (posSemidef_conjTranspose_mul_self C).isHermitian
  obtain ⟨f,hf⟩ := gram_spectrum siegel hd (gaussian_inclusion hF hc) hn
  have hh := spectral_annihilator h hf
  refine ⟨fun i => aeval (Cᴴ*C) (f i),fun i => entries_eval (hc.star.mul hc) _,
    fun i => hermitian_eval h _,?_,?_,?_⟩
  · intro i
    simpa only [map_mul,aeval_X] using
      congrArg (aeval (Cᴴ*C)) (mul_comm (X : ℚ[X]) (f i))
  · intro i j
    simpa only [map_mul] using congrArg (aeval (Cᴴ*C)) (mul_comm (f i) (f j))
  · simpa only [pricePolynomial,map_sub,map_mul,map_add,map_one,map_pow,aeval_X,
      sub_eq_zero,pow_two] using hh

end BoundaryDomains.Factor
