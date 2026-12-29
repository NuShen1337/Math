import Paper.Foundations.Groups.TableCharge
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-! # Checking the field characteristic and the constants of the 720-letter example -/

noncomputable section
namespace BoundaryDomains.Forms

theorem residue_cast (p k b n : ℕ) (hn : n < 2^k) :
    (residue p k b n : ZMod p) = (b : ZMod p)^n := by
  induction k generalizing b n with
  | zero =>
    have h : n = 0 := by simpa using hn
    simp [residue,h]
  | succ k ih =>
    rw [pow_succ] at hn
    rw [residue,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ih _ _ (by omega),
      ZMod.natCast_mod,Nat.cast_mul,← sq,← pow_mul,← pow_add,Nat.div_add_mod]

theorem lucas_residue (n : ℕ) (hn : n < 2^32) :
    ((2 : ZMod 2123366429)^n).val = residue 2123366429 32 2 n % 2123366429 := by
  have hh := residue_cast 2123366429 32 2 n hn
  rw [Nat.cast_ofNat] at hh
  rw [← hh,ZMod.val_natCast]

theorem characteristic_prime : Nat.Prime characteristic := by
  unfold characteristic
  apply lucas_primality _ 2
  · apply ZMod.val_injective
    rw [lucas_residue _ (by decide)]
    rfl
  · intro q hq hd
    have h1 : Nat.Prime 2 := by norm_num
    have h2 : Nat.Prime 29 := by norm_num
    have h3 : Nat.Prime 211 := by norm_num
    have h4 : Nat.Prime 86753 := by norm_num
    rw [show 2123366429-1=2*2*29*211*86753 by decide,hq.dvd_mul,hq.dvd_mul,
      hq.dvd_mul,hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq h1,
      Nat.prime_dvd_prime_iff_eq hq h2,Nat.prime_dvd_prime_iff_eq hq h3,
      Nat.prime_dvd_prime_iff_eq hq h4] at hd
    intro he
    have hl : Fact (1 < 2123366429) := ⟨by decide⟩
    have hv := congrArg ZMod.val he
    rcases hd with (((rfl|rfl)|rfl)|rfl)|rfl <;>
      rw [lucas_residue _ (by decide),ZMod.val_one] at hv <;>
      exact absurd hv (by decide)

theorem characteristic_bound : 46080^2 ≤ characteristic := by
  decide

theorem word_size_bound : 242*wordConstant 720 ≤ characteristic^140 := by
  unfold characteristic wordConstant
  decide

end BoundaryDomains.Forms
