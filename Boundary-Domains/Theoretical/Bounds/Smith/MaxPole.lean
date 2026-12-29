import Theoretical.Bounds.Smith.PrimeGcd

/-! # The deepest pole is the valuation of the least common denominator -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical

variable {d r p n : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {A : Block ℤ d d} {T : Block ℚ d d}

theorem depth_exp (D : Factors T.num r) (p : ℕ) (i : Fin r) :
    pole D p i = (-exponent D p i).toNat := by
  unfold pole exponent
  omega

theorem max_pole (D : Factors T.num r) (hp : p.Prime) :
    univ.sup (pole D p) = T.den.factorization p := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Nat.sub_le _ _
  by_cases hd : p ∣ T.den
  · obtain ⟨i,hi⟩ := unit_pivot D hp hd
    have hl := le_sup (f := pole D p) (mem_univ i)
    simpa [pole,hi] using hl
  · have hn := mt (hp.dvd_iff_one_le_factorization T.den_ne_zero).mpr hd
    omega

theorem sum_pole (D : Factors T.num r) (hp : p.Prime) :
    T.den.factorization p ≤ poleSum D p ∧ poleSum D p ≤ T.rank * T.den.factorization p := by
  constructor
  · rw [← max_pole D hp]
    exact Finset.sup_le fun i hi => single_le_sum (f := pole D p) (fun _ _ => Nat.zero_le _) hi
  · rw [← factor_count D]
    exact (sum_le_sum (s := univ) (fun i _ =>
      (show pole D p i ≤ T.den.factorization p from Nat.sub_le _ _))).trans_eq (by simp)

end BoundaryDomains.Bounds.LocalIndex
