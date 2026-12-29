import Paper.Bounds.LocalIndex.SmithIndex
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-! # The clearing exponent of a stacked input is the largest individual exponent -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix
open scoped Classical

variable {d p r : ℕ}

theorem denominator_lcm {I : Type} [Fintype I] (T : I → Block ℚ d d) :
    (Matrix.of (fun i : I × Fin d => T i.1 i.2)).den =
      univ.lcm (fun i => (T i).den) := by
  apply Nat.dvd_antisymm
  · apply Matrix.den_dvd_iff.mpr
    rintro ⟨i,a⟩ b
    exact Matrix.den_dvd_iff.mp
      (Finset.dvd_lcm (f := fun j => (T j).den) (mem_univ i)) a b
  · apply Finset.lcm_dvd
    intro i _
    apply Matrix.den_dvd_iff.mpr
    exact fun a b => Matrix.den_dvd_iff.mp (dvd_refl
      (Matrix.of (fun j : I × Fin d => T j.1 j.2)).den) (i,a) b

theorem shared_depth {I : Type} [Fintype I] (T : I → Block ℚ d d) (p : ℕ) :
    (Matrix.of (fun i : I × Fin d => T i.1 i.2)).den.factorization p =
      univ.sup (fun i => (T i).den.factorization p) := by
  rw [denominator_lcm]
  exact Finset.factorization_lcm (fun _ _ => Matrix.den_ne_zero _) p

end BoundaryDomains.Bounds.LocalIndex
