import Theoretical.Bounds.SchurTest.SingleColumn

/-! # Completing the square and reversing a pivot -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

variable [Fintype V] {H : Matrix V V ℂ}

theorem residual_action (h : (pack M).IsHermitian) (k : V) (x : V → ℂ) (i : V) :
    (pack (step M k) *ᵥ x) i =
      (pack M *ᵥ x) i - pack M i k * (pack M *ᵥ x) k / pack M k k := by
  simp only [mulVec,dotProduct,packed_step h,sub_mul,Finset.sum_sub_distrib]
  rw [Finset.mul_sum,Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem residual_quad (h : (pack M).IsHermitian) (k : V) (x : V → ℂ) :
    quad (pack (step M k)) x =
      quad (pack M) x - (star ((pack M *ᵥ x) k) * (pack M *ᵥ x) k / pack M k k).re := by
  have he : star ((pack M *ᵥ x) k) = ∑ i, star (x i) * pack M i k := by
    have hv := Matrix.star_mulVec (pack M) x
    rw [h.eq] at hv
    exact congrFun hv k
  rw [quad,quad,← Complex.sub_re,he]
  congr 1
  simp only [dotProduct,Pi.star_apply,residual_action h,mul_sub,Finset.sum_sub_distrib]
  rw [Finset.sum_mul,Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem reverse_quad [DecidableEq V] (h : (pack M).IsHermitian) (k : V) (x : V → ℂ)
    (ha : pack M k k ≠ 0) :
    quad (pack M) (x + Pi.single k (-((pack M *ᵥ x) k) / pack M k k)) =
      quad (pack (step M k)) x := by
  let z := (pack M *ᵥ x) k
  let a := pack M k k
  have hs : star a = a := h.apply k k
  have hn : a ≠ 0 := ha
  rw [quad_shift h,residual_quad h]
  change _ + 2 * (star z * (-z/a)).re + (star (-z/a)*(a * (-z/a))).re =
    _ - (star z * z/a).re
  rw [mul_div_cancel₀ _ hn,star_div₀,star_neg,hs,
    show star z * (-z/a) = -(star z*z/a) by ring,
    show (-star z/a) * (-z) = star z*z/a by ring,Complex.neg_re]
  ring

end BoundaryDomains.Bounds.Schur
