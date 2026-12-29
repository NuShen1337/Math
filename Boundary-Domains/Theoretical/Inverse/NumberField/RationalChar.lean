import Statement.Inverse.ScalarExtension.SquareCitation
import Theoretical.Foundations.Coefficients.EntryAlgebra
import Theoretical.Inverse.Spectra.OrderedPair

/-! # The characteristic polynomial of a Hermitian Gaussian rational matrix -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

theorem gaussian_inclusion (h : F = .rational ∨ F = .gaussian)
    (hm : Entries F M) : Entries .gaussian M := by
  rcases h with rfl|rfl
  · intro i j
    obtain ⟨a,ha⟩ := hm i j
    rw [ha]
    exact Coeff.rational_scalar _ _
  exact hm

theorem char_coeff (hm : Entries F M) (n : ℕ) :
    F.admits (M.charpoly.coeff n) := by
  obtain ⟨K,hk⟩ := F.subfield
  let A : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => ⟨M i j,(hk _).mpr (hm i j)⟩
  have he : A.map K.subtype = M := rfl
  rw [← hk,← he,charpoly_map,coeff_map]
  exact (A.charpoly.coeff n).property

theorem real_char_coeff (h : M.IsHermitian) (n : ℕ) : (M.charpoly.coeff n).im = 0 := by
  have he : M.map (starRingEnd ℂ) = Mᵀ := congrArg Matrix.transpose h
  have he' : star (M.charpoly.coeff n) = M.charpoly.coeff n := by
    change starRingEnd ℂ _ = _
    rw [← coeff_map,← charpoly_map,he,charpoly_transpose]
  have hh := congrArg Complex.im he'
  simp only [Complex.star_def,Complex.conj_im] at hh
  linarith

theorem rational_charpoly (hm : Entries .gaussian M) (h : M.IsHermitian) :
    ∃ p : ℚ[X], p ≠ 0 ∧ p.map (algebraMap ℚ ℂ) = M.charpoly := by
  have hh : M.charpoly ∈ Polynomial.lifts (algebraMap ℚ ℂ) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro n
    obtain ⟨a,b,he⟩ := char_coeff hm n
    refine ⟨a,?_⟩
    apply Complex.ext
    · rw [he]
      simp
    · simp [real_char_coeff h]
  obtain ⟨p,hp⟩ := hh
  refine ⟨p,?_,hp⟩
  intro h₀
  rw [h₀,map_zero] at hp
  exact (Matrix.charpoly_monic M).ne_zero hp.symm

end BoundaryDomains.Factor
