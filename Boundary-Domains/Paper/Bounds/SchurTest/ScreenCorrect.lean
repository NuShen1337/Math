import Theoretical.Bounds.SchurTest.PositiveSweep
import Theoretical.Bounds.SchurTest.Rejected
import Theoretical.Foundations.Coefficients.FieldArithmetic

/-! # Boolean semidefinite testing with exact certificates over rational coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable [Fintype V] {H : Matrix V V ℂ}

variable {S : Subfield ℂ}

theorem reject_coordinates (h : (pack M).IsHermitian) (xs : List V)
    (hr : inspect M xs = false) :
    ∃ x : V → ℂ, (∀ i, Coeff.gaussian.admits (x i)) ∧ quad (pack M) x < 0 := by
  obtain ⟨K,hk⟩ := Coeff.subfield .gaussian
  have hs (i j) : pack M i j ∈ K := (hk _).mpr ⟨M.1 i j,M.2 i j,rfl⟩
  obtain ⟨x,hx,hn⟩ := rejected h hs xs (by simp [hr])
  exact ⟨x,fun i => (hk _).mp (hx i),hn⟩

theorem inspect_iff (h : (pack M).IsHermitian) {xs : List V} (hc : ∀ i, i ∈ xs) :
    inspect M xs = true ↔ (pack M).PosSemidef := by
  refine ⟨accepted_psd h hc,fun hp => ?_⟩
  cases hh : inspect M xs with
  | true => rfl
  | false =>
    obtain ⟨x,_,hn⟩ := reject_coordinates h xs hh
    exact ((quad_nonneg h).mp hp x).not_gt hn |>.elim

end BoundaryDomains.Bounds.Schur
