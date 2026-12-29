import Theoretical.Bounds.Smith.IntegerBasis
import Theoretical.Bounds.Smith.ClearedFactors

/-! # Constructing the integral factorization, including singular matrices -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical

variable {d r p n : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {A : Block ℤ d d} {T : Block ℚ d d}

theorem integral_factors (A : Block ℤ d d) : ∃ r, Nonempty (Factors A r) := by
  obtain ⟨r,s⟩ := A.mulVecLin.range.smithNormalForm (Pi.basisFun ℤ (Fin d))
  obtain ⟨L,U,hU,hL⟩ := smith_columns s
  obtain ⟨M,V,hV,hM⟩ := smith_rows A s
  refine ⟨r,⟨L,M,U,V,s.a,?_,hU,hV,?_⟩⟩
  · intro i hi
    have h := s.snf i
    rw [hi,zero_smul] at h
    exact s.bN.ne_zero i (Subtype.ext h)
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    rw [Matrix.toLin'_apply,← mulVec_mulVec,hM,hL]
    rfl

theorem factor_count (D : Factors T.num r) : r = T.rank := by
  obtain ⟨E,_⟩ := transfer D (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
  have h : (T.num.map ((↑) : ℤ → ℚ)).rank = r := factor_rank E
  have ht := congrArg Matrix.rank T.inv_denom_smul_num
  rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
    (inv_ne_zero (Nat.cast_ne_zero.mpr T.den_ne_zero)))] at ht
  exact h.symm.trans ht

end BoundaryDomains.Bounds.LocalIndex
