import Statement.Bounds.LocalSmith.LocalPowers
import Theoretical.Bounds.LocalIndex.CommonValue

/-! # A negative diagonal exponent imposes one residue condition -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open scoped Classical

open Matrix

variable {d p : ℕ} [hp : Fact p.Prime]

theorem integral_power (z : ℤ_[p]) (k : Option ℤ) :
    (∃ w : ℤ_[p], localPower p k * (z:ℚ_[p]) = (w:ℚ_[p])) ↔
      PadicInt.toZModPow (depth k) z = 0 := by
  rw [residue_zero]
  rcases k with _ | k
  · simp [depth,localPower]
    exact ⟨0,rfl⟩
  cases k with
  | ofNat n =>
    have hd : depth (some (Int.ofNat n)) = 0 := by
      change (-(n:ℤ)).toNat = 0
      omega
    rw [hd,pow_zero,iff_true_intro (one_dvd _),iff_true]
    refine ⟨(p:ℤ_[p])^n * z,?_⟩
    rw [PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast]
    exact congrArg (· * (z:ℚ_[p])) (zpow_natCast (p:ℚ_[p]) n)
  | negSucc n =>
    have hd : depth (some (Int.negSucc n)) = n+1 := by simp only [depth];omega
    have h0 : (p:ℚ_[p])^(n+1) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    rw [hd,localPower,zpow_negSucc]
    constructor
    · rintro ⟨w,h⟩
      refine ⟨w,Subtype.ext ?_⟩
      rw [PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast,← h,mul_inv_cancel_left₀ h0]
    · rintro ⟨w,rfl⟩
      refine ⟨w,?_⟩
      rw [PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast,inv_mul_cancel_left₀ h0]

theorem changed_onto (V : (Block ℤ_[p] d d)ˣ) (k : Fin d → Option ℤ) :
    Function.Surjective (changedDigits V k) := by
  intro y
  let z : Fin d → ℤ_[p] := fun i => ((y i).val:ℤ_[p])
  refine ⟨V.val *ᵥ z,?_⟩
  funext i
  change PadicInt.toZModPow (depth (k i)) (((V⁻¹).val *ᵥ (V.val *ᵥ z)) i) = y i
  have h : (V⁻¹).val * V.val = 1 := Units.inv_mul V
  rw [Matrix.mulVec_mulVec,h,one_mulVec]
  exact (map_natCast _ _).trans (ZMod.natCast_zmod_val (y i))

end BoundaryDomains.Bounds.LocalIndex
