import Statement.Bounds.SchurArithmetic.OperationData
import Theoretical.Bounds.SchurBits.FractionBound

/-! # Cross products and reduction of a rational arithmetic operation -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

theorem fits_width {t : Trial} {B : ℕ} (h : Fits t B) :
    width t.value ≤ B := by
  obtain ⟨hn,hv,_,_,hu,hd⟩ := h
  rw [hv]
  exact quotient_width hn (Nat.size_le.mp hu) (Nat.size_le.mp hd)

theorem fits_mono {t : Trial} {B C : ℕ} (h : Fits t B) (hc : B ≤ C) :
    Fits t C := by
  obtain ⟨hn,hv,hl,hr,hu,hd⟩ := h
  exact ⟨hn,hv,hl.trans hc,hr.trans hc,hu.trans hc,hd.trans hc⟩

theorem integer_product {x y : ℤ} {B C : ℕ}
    (hx : x.natAbs < 2^B) (hy : y.natAbs < 2^C) :
    (x*y).natAbs < 2^(B+C) := by
  rw [Int.natAbs_mul,pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt hx.le hy (by positivity)

theorem one_product (t : Trial) {B : ℕ} (hr : t.right = 0) (hn : t.den ≠ 0)
    (hv : t.value = (t.left:ℚ)/(t.den:ℚ)) (hl : t.left.natAbs < 2^B)
    (hd : t.den.natAbs < 2^B) : Fits t B := by
  simp only [Fits,hr,add_zero,Nat.size_le]
  exact ⟨hn,hv,hl,by simp,hl,hd⟩

theorem two_products (t : Trial) {B : ℕ} (hn : t.den ≠ 0)
    (hv : t.value = ((t.left+t.right:ℤ):ℚ)/(t.den:ℚ))
    (hl : t.left.natAbs < 2^B) (hr : t.right.natAbs < 2^B)
    (hd : t.den.natAbs < 2^B) : Fits t (B+1) := by
  have hm : (2:ℕ)^B ≤ 2^(B+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have hu : (t.left+t.right).natAbs < 2^(B+1) := by
    rw [pow_succ,mul_two]
    exact (Int.natAbs_add_le _ _).trans_lt (Nat.add_lt_add hl hr)
  simp only [Fits,Nat.size_le]
  exact ⟨hn,hv,hl.trans_le hm,hr.trans_le hm,hu,hd.trans_le hm⟩

theorem integer_den {x : ℚ} {B : ℕ} (hx : width x ≤ B) :
    (x.den:ℤ).natAbs < 2^B := by
  simpa using (width_le_iff.mp hx).2

theorem den_nonzero (x : ℚ) : (x.den:ℤ) ≠ 0 := by
  exact_mod_cast x.den_ne_zero

end BoundaryDomains.Bounds.Schur
