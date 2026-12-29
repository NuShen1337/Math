import Theoretical.Bounds.SchurBits.CoordinateSize
import Paper.Bounds.Schur.SchurMinors

/-! # A polynomial bound for every stored rational entry in arbitrary pivot order -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable [Fintype V]

theorem intermediate_size (h : (pack M).IsHermitian) (xs : List V) (i j : V) :
    width ((sweep M xs).1 i j) ≤ stateBits (Fintype.card V) (inputBits M) ∧
      width ((sweep M xs).2 i j) ≤ stateBits (Fintype.card V) (inputBits M) := by
  obtain ⟨_,hd,hv⟩ := sweep_ratio h xs i j
  exact ratio_size h hd hv

theorem state_bound (h : (pack M).IsHermitian) (xs : List V) :
    inputBits (sweep M xs) ≤ stateBits (Fintype.card V) (inputBits M) := by
  exact Finset.sup_le fun p _ => max_le_iff.mpr (intermediate_size h xs p.1 p.2)

end BoundaryDomains.Bounds.Schur
