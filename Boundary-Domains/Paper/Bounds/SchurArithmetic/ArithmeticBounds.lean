import Theoretical.Bounds.SchurArithmetic.WorkTrace
import Paper.Bounds.SchurBits.IntermediateSize

/-! # Every arithmetic operation before and after rational reduction -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable [Fintype V]

theorem work_size (h : (pack M).IsHermitian) (xs : List V) (k i j : V)
    {t : Trial} (ht : t ∈ work (sweep M xs) k i j) :
    Fits t (workBits (Fintype.card V) (inputBits M)) ∧
      width t.value ≤ workBits (Fintype.card V) (inputBits M) := by
  have hw := work_fits (intermediate_size h xs) ht
  exact ⟨hw,fits_width hw⟩

theorem update_trace (h : (pack M).IsHermitian) (xs : List V) (k i j : V)
    (hp : (sweep M xs).1 k k ≠ 0) :
    let N := sweep M (xs ++ [k])
    let ts := work (sweep M xs) k i j
    (ts.map Trial.value).drop 8 = [N.1 i j,N.2 i j] ∧
      ∀ t ∈ ts, Fits t (workBits (Fintype.card V) (inputBits M)) ∧
        width t.value ≤ workBits (Fintype.card V) (inputBits M) := by
  refine ⟨?_,fun _ ht => work_size h xs k i j ht⟩
  rw [work_values _ _ _ _ hp,sweep_append]
  rfl

end BoundaryDomains.Bounds.Schur
