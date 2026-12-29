import Theoretical.Bounds.SchurBits.BitFormat

/-! # Reduction to lowest terms cannot increase either integer magnitude -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

theorem reduced_bound {a b : ℤ} (hb : b ≠ 0) :
    ((a:ℚ)/b).num.natAbs ≤ a.natAbs ∧ ((a:ℚ)/b).den ≤ b.natAbs := by
  by_cases ha : a = 0
  · subst a
    simpa using (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hb))
  rw [← Rat.divInt_eq_div]
  exact ⟨Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd a hb) ha,
    by simpa using Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd a b) hb⟩

theorem quotient_width {a b : ℤ} {L : ℕ} (hb : b ≠ 0)
    (hu : a.natAbs < 2^L) (hv : b.natAbs < 2^L) :
    width ((a:ℚ)/b) ≤ L := by
  obtain ⟨hm,hn⟩ := reduced_bound (a:=a) hb
  exact width_le_iff.mpr ⟨hm.trans_lt hu,hn.trans_lt hv⟩

theorem padded_width {a b : ℤ} {L : ℕ} (hb : b ≠ 0)
    (hu : a.natAbs ≤ 2^L) (hv : b.natAbs ≤ 2^L) :
    width ((a:ℚ)/b) ≤ L+1 := by
  have he : 2^L < (2:ℕ)^(L+1) := by
    rw [pow_succ]
    have h : (0:ℕ) < 2^L := by positivity
    omega
  exact quotient_width hb (hu.trans_lt he) (hv.trans_lt he)

end BoundaryDomains.Bounds.Schur
