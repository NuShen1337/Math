import Statement.Bounds.SchurResidual.IntegerInput
import Theoretical.Bounds.SchurBits.ClearedMinor
import Theoretical.Bounds.SchurBits.FractionBound

/-! # Bounding integer entries by the binary input lengths -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix FiniteTest Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {d b p q n : ℕ} {U V : IntBlock d}

variable {L : ℕ}

theorem scale_input (b p q : ℕ) :
    b ≤ 2^scaleBits b p q ∧ p ≤ 2^scaleBits b p q ∧ q ≤ 2^scaleBits b p q := by
  have hb : b.size ≤ scaleBits b p q := le_max_left _ _
  have hpq : max p.size q.size ≤ scaleBits b p q := le_max_right _ _
  exact ⟨(Nat.size_le.mp hb).le,(Nat.size_le.mp (max_le_iff.mp hpq).1).le,
    (Nat.size_le.mp (max_le_iff.mp hpq).2).le⟩

theorem scalar_product_bound (hb : b ≤ 2^L) (hp : p ≤ 2^L) :
    p*b*b ≤ 2^(3*L) := by
  rw [show 3*L = L+L+L by omega,pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul hp hb) hb

theorem entry_bound (hb : b ≤ 2^L) {z : GaussianInt}
    (hz : |z.re| ≤ (b:ℤ) ∧ |z.im| ≤ (b:ℤ)) :
    ‖GaussianInt.toComplex z‖ ≤ (2:ℝ)^(L+1) := by
  have hr : z.re.natAbs ≤ b := by
    rw [← Int.natCast_natAbs] at hz
    exact_mod_cast hz.1
  have hi : z.im.natAbs ≤ b := by
    have h := hz.2
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  exact gaussian_bound _ (hr.trans hb) (hi.trans hb)

theorem integer_width {a : ℤ} (ha : a.natAbs ≤ 2^L) :
    width (a:ℚ) ≤ L+1 := by
  have h := padded_width (b := 1) (by decide) ha (by
    change 1 ≤ (2:ℕ)^L
    exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  simpa using h

theorem present_bound {P : IntBlock d}
    (h : ∀ i j, ‖scalarMap P i j‖ ≤ (2:ℝ)^L) :
    inputBits (present P) ≤ L+1 := by
  refine Finset.sup_le fun e _ => max_le ?_ ?_
  · exact integer_width (component_bound (z := P e.1 e.2) (h e.1 e.2)).1
  · exact integer_width (component_bound (z := P e.1 e.2) (h e.1 e.2)).2

end BoundaryDomains.Bounds.Schur
