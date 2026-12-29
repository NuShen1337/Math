import Theoretical.Inverse.Grassmann.GrassBounds

/-! # The factor remaining after removing a common geometric divisor -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset
open scoped Classical

variable {p m n k q l r s a b i : ℕ}

theorem residue_iff (hq : 1 < q) (l a : ℕ) :
    l ∣ q^a-1 ↔ period q l ∣ a := by
  have h := pow_pos (Nat.zero_lt_of_lt hq) a
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub h,Nat.cast_one,sub_eq_zero,
    Nat.cast_pow,period,orderOf_dvd_iff_pow_eq_one]

theorem geometric_split (hq : 1 < q) (hd : r ∣ a) :
    q^a-1 = (q^r-1) * ∑ i ∈ Finset.range (a/r), (q^r)^i := by
  have h := geom_sum_mul_add (q^r-1) (a/r)
  have hh : q^r-1+1 = q^r := Nat.sub_add_cancel (pow_pos (Nat.zero_lt_of_lt hq) _)
  rw [hh,← pow_mul,Nat.mul_div_cancel' hd] at h
  rw [mul_comm]
  exact (Nat.sub_eq_of_eq_add h.symm)

theorem geometric_unit (hr : period q l ∣ r) (ha : ¬ l ∣ a) :
    ¬ l ∣ ∑ i ∈ Finset.range a, (q^r)^i := by
  have he := orderOf_dvd_iff_pow_eq_one.mp (show orderOf (q : ZMod l) ∣ r from hr)
  rw [← ZMod.natCast_eq_zero_iff] at ha ⊢
  simp only [Nat.cast_sum,Nat.cast_pow,he,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact ha

theorem common_factor (hq : 1 < q) (hr : 0 < r) (hp : period q l ∣ r)
    (ha : r ∣ a) (hb : r ∣ b) (hl : ¬ l ∣ a/r) :
    ∃ c x y : ℕ, 0 < c ∧ q^a-1 = c*x ∧ q^b-1 = c*y ∧ ¬ l ∣ x := by
  exact ⟨_,_,_,Nat.sub_pos_of_lt (one_lt_pow₀ hq hr.ne'),geometric_split hq ha,
    geometric_split hq hb,geometric_unit hp hl⟩

end BoundaryDomains.Phase
