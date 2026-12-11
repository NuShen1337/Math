import Theoretical.Witness.OrderedClassicalQuantumUpper
import Theoretical.Quantum.QuantumRoundBounds

open scoped BigOperators

namespace NPOracle.QuantumQuery

open OrderedGramSDP OrderedAdversary

/-- At fixed round count and positive advantage, the minimum fixed-schedule
query budget is bounded on both sides by constant multiples of the rank-count root. -/
theorem ordered_fixed_round_rate {r : Nat} {γ : ℝ} (hr : 0 < r) (hγ : 0 < γ)
    (hγmax : γ ≤ 1 / 2) :
    ∃ cutoff lower upper : ℝ, 0 < cutoff ∧ 0 < lower ∧ 0 < upper ∧
      ∀ a : Nat, cutoff ≤ (a + 1 : ℝ) →
        (∀ width : Nat → Nat, LinearBitAchieves a width r (1 / 2 + γ) →
          lower * (a + 1 : ℝ) ^ (1 / (r : ℝ)) ≤ ∑ t ∈ Finset.range r, (width t : ℝ)) ∧
        ∃ width : Nat → Nat, LinearBitAchieves a width r (1 / 2 + γ) ∧
          (∑ t ∈ Finset.range r, (width t : ℝ)) ≤ upper * (a + 1 : ℝ) ^ (1 / (r : ℝ)) := by
  let C : ℝ := 16 * (r : ℝ) ^ 2 / γ ^ 2 + 1
  let e : ℝ := 1 / (r : ℝ)
  let factor : ℝ := (2 : ℝ) ^ e
  have hC : 0 < C := by dsimp [C]; positivity
  have hf : 0 < factor := by dsimp [factor]; positivity
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨2 * (2 * C) ^ r, (r : ℝ) / (factor * (2 * C)), (r : ℝ),
    by positivity, by positivity, hr', ?_⟩
  intro a ha
  constructor
  · intro width hw
    obtain ⟨B, finite, P, _, hP⟩ := hw
    have h : Achieves (thresholdAnswer (a := a)) parityLabel (stoppedWidth width r) r (1 / 2 + γ) :=
      ⟨B, finite, P, hP⟩
    have hlow := fixed_round_power_lower hγ hr h ha
    rw [Real.div_rpow (by positivity) (by positivity)] at hlow
    have hs : (∑ t ∈ Finset.range r, (stoppedWidth width r t : ℝ)) =
        ∑ t ∈ Finset.range r, (width t : ℝ) :=
      Finset.sum_congr rfl fun t ht => by simp [stoppedWidth, Finset.mem_range.mp ht]
    rw [hs] at hlow
    apply le_of_lt
    convert hlow using 1
    change (r : ℝ) / (factor * (2 * C)) * (a + 1 : ℝ) ^ e =
      (r : ℝ) * ((a + 1 : ℝ) ^ e / factor) / (2 * C)
    field_simp
  · let x : ℝ := (a + 1 : ℝ) ^ e
    let width : Nat → Nat := fun _ => ⌈x⌉₊ - 1
    obtain ⟨B, finite, P, hg, hP⟩ := ordered_classical_root_upper (a := a) hr
    refine ⟨width, ⟨B, finite, P, hg, fun i => (show 1 / 2 + γ ≤ 1 by linarith).trans (hP i)⟩, ?_⟩
    have hx : 0 < x := Real.rpow_pos_of_pos (by positivity) _
    have hceil : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx
    have hwidth : (↑(⌈x⌉₊ - 1) : ℝ) ≤ x := by
      rw [Nat.cast_sub hceil, Nat.cast_one]
      linarith only [Nat.ceil_lt_add_one hx.le]
    calc
      _ = (r : ℝ) * (↑(⌈x⌉₊ - 1) : ℝ) := by simp [width]
      _ ≤ (r : ℝ) * x := mul_le_mul_of_nonneg_left hwidth hr'.le

end NPOracle.QuantumQuery
