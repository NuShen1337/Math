import Theoretical.Inverse.NumberField.SpectralSquares
import Theoretical.Inverse.NumberField.RationalRoot

/-! # One rational correction on every eigenspace of a contraction -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

theorem gram_eigenvalue (hd : 0 < d) (hn : ‖C‖ ≤ 1) (i : Fin d) :
    (posSemidef_conjTranspose_mul_self C).isHermitian.eigenvalues i ∈ Set.Icc (0:ℝ) 1 := by
  let : NeZero d := ⟨hd.ne'⟩
  have h := posSemidef_conjTranspose_mul_self C
  have hh := _root_.spectrum.norm_le_norm_of_mem (h.isHermitian.eigenvalues_mem_spectrum_real i)
  rw [Real.norm_eq_abs,abs_of_nonneg (h.eigenvalues_nonneg i),
    show ‖Cᴴ*C‖ = ‖C‖*‖C‖ from CStarRing.norm_star_mul_self] at hh
  exact ⟨h.eigenvalues_nonneg i,hh.trans ((mul_le_of_le_one_right (norm_nonneg _) hn).trans hn)⟩

theorem gram_spectrum (siegel : SiegelFourSquares) (hd : 0 < d)
    (hc : Entries .gaussian C) (hn : ‖C‖ ≤ 1) :
    ∃ f : Fin 4 → ℚ[X], ∀ i, aeval
      ((posSemidef_conjTranspose_mul_self C).isHermitian.eigenvalues i)
        (pricePolynomial f) = 0 := by
  let h := (posSemidef_conjTranspose_mul_self C).isHermitian
  obtain ⟨p,hp,he⟩ := rational_charpoly (hc.star.mul hc) h
  have hr (y : ℝ) (hy : aeval y p = 0) : y ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨i,rfl⟩ := (char_root_iff h he y).mp hy
    exact gram_eigenvalue hd hn i
  obtain ⟨f,hf⟩ := simultaneous_squares siegel hp hr (univ.image h.eigenvalues) (by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact (char_root_iff h he _).mpr ⟨i,rfl⟩)
  exact ⟨f,fun i => hf _ (mem_image_of_mem _ (mem_univ i))⟩

end BoundaryDomains.Factor
