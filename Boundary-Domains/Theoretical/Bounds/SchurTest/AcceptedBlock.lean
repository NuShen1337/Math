import Theoretical.Bounds.SchurTest.PositiveSweep
import Statement.Bounds.Schur.BorderData

/-! # A successful prefix has a positive semidefinite pivot block -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

theorem pivot_subset (M : Data V) (xs : List V) :
    ∀ i ∈ pivots M xs, i ∈ xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [pivots]
  | append_singleton xs k ih =>
    rw [pivots_append]
    split
    · exact fun i hi => List.mem_append_left _ (ih i hi)
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · simp
      · exact List.mem_append_left _ (ih i h)

variable [Fintype V] {xs : List V}

theorem removed_psd (h : (pack M).IsHermitian) (hs : inspect M xs = true) :
    (pack M - pack (sweep M xs)).PosSemidef := by
  apply (quad_nonneg (h.sub (sweep_hermitian h xs))).mpr
  intro x
  rw [quad,Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re]
  exact sub_nonneg.mpr (successful_loss h xs hs x)

theorem block_psd (h : (pack M).IsHermitian) (hs : inspect M xs = true) :
    (principal (pack M) (pivots M xs)).PosSemidef := by
  have he : principal (pack M) (pivots M xs) =
      (pack M - pack (sweep M xs)).submatrix (pivots M xs).get (pivots M xs).get := by
    apply Matrix.ext
    intro i j
    have hi := pivot_subset M xs _ (List.get_mem (pivots M xs) i)
    simp only [principal,submatrix_apply,Matrix.sub_apply,inspected_zero h hs _ hi,sub_zero]
  rw [he]
  exact (removed_psd h hs).submatrix _

end BoundaryDomains.Bounds.Schur
