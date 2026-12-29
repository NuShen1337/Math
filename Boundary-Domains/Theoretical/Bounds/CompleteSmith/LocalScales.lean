import Theoretical.Bounds.LocalIndex.CommonValue

/-! # Removing the unit factors from nonzero rational pivots -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical Matrix
variable {d r p n : ℕ} {A : Block ℤ r d} {B : Block ℤ d r} {T : Block ℚ d d}

variable [Fact p.Prime]

theorem normal_pivot (p : ℕ) [Fact p.Prime] {a : ℤ} {b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u : ℤ_[p]ˣ,
      (u.val : ℚ_[p]) * ((a : ℚ_[p]) / b) =
        (p : ℚ_[p]) ^ ((a.natAbs.factorization p : ℤ) - b.factorization p) := by
  have ha' : (a : ℤ_[p]) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℤ_[p]) ≠ 0 := by exact_mod_cast hb
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let u := PadicInt.unitCoeff hb' * (PadicInt.unitCoeff ha')⁻¹
  have h : u.val * (a : ℤ_[p]) * p^b.factorization p =
      (p : ℤ_[p])^a.natAbs.factorization p * b := by
    rw [PadicInt.unitCoeff_spec ha',PadicInt.unitCoeff_spec hb',int_value,nat_value]
    dsimp only [u,Units.val_mul]
    rw [← mul_assoc,mul_assoc (PadicInt.unitCoeff hb').val,Units.inv_mul,mul_one]
    ring
  refine ⟨u,?_⟩
  rw [zpow_sub₀ hp,zpow_natCast,zpow_natCast,← mul_div_assoc,
    div_eq_div_iff (by exact_mod_cast hb) (pow_ne_zero _ hp)]
  exact congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) h

end BoundaryDomains.Bounds.LocalIndex
