import Theoretical.Bounds.SchurTest.CertifiedRows
import Theoretical.Bounds.SchurTest.ResidualForm

/-! # Every accepted scalar elimination subtracts a nonnegative square -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable [Fintype V] {H : Matrix V V ℂ}

theorem pivot_loss (h : (pack M).IsHermitian) (k : V) (x : V → ℂ) :
    quad (pack M) x - quad (pack (step M k)) x =
      Complex.normSq ((pack M *ᵥ x) k) / (M.1 k k:ℝ) := by
  rw [residual_quad h,sub_sub_cancel,packed_diagonal h k,← Complex.ofReal_ratCast,
    Complex.div_ofReal_re]
  change ((starRingEnd ℂ) _ * _).re / _ = _
  rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]

theorem successful_loss (h : (pack M).IsHermitian) (xs : List V)
    (hs : inspect M xs = true) (x : V → ℂ) :
    quad (pack (sweep M xs)) x ≤ quad (pack M) x := by
  induction xs generalizing M with
  | nil => exact le_rfl
  | cons k xs ih =>
    rw [inspect,Bool.and_eq_true] at hs
    apply (ih (step_hermitian h k) hs.2).trans
    apply sub_nonneg.mp
    rw [pivot_loss h]
    exact div_nonneg (Complex.normSq_nonneg _) (by exact_mod_cast ((gate_iff _ _).mp hs.1).1)

theorem accepted_psd (h : (pack M).IsHermitian) {xs : List V}
    (hc : ∀ i, i ∈ xs) (hs : inspect M xs = true) : (pack M).PosSemidef := by
  have hz : pack (sweep M xs) = 0 := Matrix.ext fun i => inspected_zero h hs i (hc i)
  rw [quad_nonneg h]
  intro x
  have he := successful_loss h xs hs x
  simpa [hz,quad] using he

end BoundaryDomains.Bounds.Schur
