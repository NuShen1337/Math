import Theoretical.Inverse.GramSupport.RatioMatrix

/-! # The exact spectral square identity over both rational fields -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d : ℕ} {A M : Square d} {f : Fin 4 → ℚ[X]} {t : ℝ}

theorem supported_squares (siegel : SiegelFourSquares) (hd : 0 < d)
    (hF : F = .rational ∨ F = .gaussian) (hc : Entries F A) (hn : ‖A‖ ≤ 1) :
    let M := Aᴴ*A
    let h := (posSemidef_conjTranspose_mul_self A).isHermitian
    ∃ g : Fin 4 → ℚ[X],
      let H := fun i => aeval M (g i)
      (∀ i, eval 0 (g i) = 0) ∧
      (∀ i, Entries F (H i)) ∧ (∀ i, (H i).IsHermitian) ∧
      (∀ i, M * H i = H i * M) ∧ (∀ i j, H i * H j = H j * H i) ∧
      (∀ i, ∀ v : Fin d → ℂ, A *ᵥ v = 0 → H i *ᵥ v = 0) ∧
      H 0*H 0 + H 1*H 1 + H 2*H 2 + H 3*H 3 = gramRatio h := by
  have h := (posSemidef_conjTranspose_mul_self A).isHermitian
  obtain ⟨f,hf⟩ := gram_spectrum siegel hd (gaussian_inclusion hF hc) hn
  refine ⟨onRange f,onRange_zero f,fun i => entries_eval (hc.star.mul hc) _,
    fun i => hermitian_eval h _,?_,?_,onRange_kernel f,?_⟩
  · intro i
    simpa only [map_mul,aeval_X] using
      congrArg (aeval (Aᴴ*A)) (mul_comm (X : ℚ[X]) (onRange f i))
  · intro i j
    simpa only [map_mul] using congrArg (aeval (Aᴴ*A)) (mul_comm (onRange f i) (onRange f j))
  · simpa only [fourSum,map_add,map_mul,pow_two] using
      ratio_identity h (fourSum (onRange f)) (fun i => onRange_value (hf i))

end BoundaryDomains.Factor
