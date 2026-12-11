import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

namespace NPOracle

/-- P1's geometric list contains a separating integer threshold within
`bits * ceil(2 / delta)` candidate exponents. The score bound is encoded
by `Splus + 1 < 2^bits`. -/
theorem geometric_separator (Splus : Nat) (Sminus : ℤ) (δ : ℝ)
    (hδ : 0 < δ) (hgap : δ * ((Splus : ℝ) + 1) ≤ (Splus : ℝ) - Sminus)
    (bits : Nat) (hbits : Splus + 1 < 2 ^ bits) :
    ∃ j < Nat.ceil (2 / δ) * bits,
      Sminus < (Nat.ceil ((1 + δ / 2) ^ j) : ℤ) - 1 ∧
      (Nat.ceil ((1 + δ / 2) ^ j) : ℤ) - 1 ≤ Splus := by
  let m : Nat := Splus + 1
  let u : ℝ := 1 + δ / 2
  let stride := Nat.ceil (2 / δ)
  have hu : 0 < u := by dsimp [u]; linarith
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hs : (2 : ℝ) ≤ u ^ stride := by
    have hd := (div_le_iff₀ hδ).mp (Nat.le_ceil (2 / δ))
    have hb := one_add_mul_le_pow (a := δ / 2) (by linarith) stride
    dsimp only [u]
    change (2 : ℝ) ≤ (1 + δ / 2) ^ stride
    change (2 : ℝ) ≤ (stride : ℝ) * δ at hd
    nlinarith only [hb, hd]
  have hpower : (2 : ℝ) ^ bits ≤ u ^ (stride * bits) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hs bits
  have hbig : (m : ℝ) < u ^ (stride * bits) := (by exact_mod_cast hbits : (m : ℝ) < (2 : ℝ) ^ bits).trans_le hpower
  let P (k : Nat) := m < Nat.ceil (u ^ k)
  have hex : ∃ k, P k := ⟨stride * bits, Nat.add_one_le_ceil_iff.mpr hbig⟩
  have hhi : Nat.find hex ≤ stride * bits := Nat.find_min' hex (Nat.add_one_le_ceil_iff.mpr hbig)
  have hcross := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro he
    change P (Nat.find hex) at hcross
    rw [he] at hcross
    simp [P, m] at hcross
  let j := Nat.find hex - 1
  have hj : j + 1 = Nat.find hex := by dsimp [j]; omega
  have hjlt : j < Nat.find hex := by omega
  have hgrid : Nat.ceil (u ^ j) ≤ m := by
    exact Nat.le_of_not_lt (Nat.find_min hex hjlt)
  have hnext : (m : ℝ) < (u ^ j) * u := by
    rw [← pow_succ, hj]
    exact Nat.add_one_le_ceil_iff.mp hcross
  have hbad : (Sminus : ℝ) + 1 ≤ (1 - δ) * (m : ℝ) := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    nlinarith only [hgap]
  have hu' : u * (1 - δ) < 1 := by
    dsimp [u]
    nlinarith only [hδ, sq_nonneg δ]
  have hbadMul := mul_le_mul_of_nonneg_right hbad hu.le
  have hmul := mul_lt_mul_of_pos_right hu' hm
  have hsml : ((Sminus : ℝ) + 1) * u < u ^ j * u := by
    nlinarith only [hbadMul, hmul, hnext]
  have hsml' : (Sminus : ℝ) + 1 < (Nat.ceil (u ^ j) : ℝ) :=
    (lt_of_mul_lt_mul_right hsml hu.le).trans_le (Nat.le_ceil _)
  have hInt : Sminus + 1 < (Nat.ceil (u ^ j) : ℤ) := by exact_mod_cast hsml'
  refine ⟨j, hjlt.trans_le hhi, ?_, ?_⟩
  · change Sminus < (Nat.ceil (u ^ j) : ℤ) - 1
    omega
  · change (Nat.ceil (u ^ j) : ℤ) - 1 ≤ Splus
    omega

end NPOracle
