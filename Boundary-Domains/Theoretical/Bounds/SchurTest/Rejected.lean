import Theoretical.Bounds.SchurTest.PivotFailure
import Theoretical.Bounds.SchurTest.ReversePivot

/-! # A rejection certificate over the original coefficient field -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable [Fintype V] {H : Matrix V V ℂ}

variable {S : Subfield ℂ}

theorem rejected (h : (pack M).IsHermitian) (hs : ∀ i j, pack M i j ∈ S)
    (xs : List V) (hr : inspect M xs ≠ true) :
    ∃ x : V → ℂ, (∀ i, x i ∈ S) ∧ quad (pack M) x < 0 := by
  induction xs generalizing M with
  | nil => simp [inspect] at hr
  | cons k xs ih =>
    by_cases hk : gate M k = true
    · have hh : inspect (step M k) xs ≠ true := by simpa [inspect,hk] using hr
      obtain ⟨x,hx,hn⟩ := ih (step_hermitian h k) (step_subfield h hs k) hh
      obtain ⟨y,hy,he⟩ := reverse_pivot h hs hx k
      exact ⟨y,hy,he.trans_lt hn⟩
    · exact failed_gate h hs hk

end BoundaryDomains.Bounds.Schur
