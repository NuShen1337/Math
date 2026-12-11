import Theoretical.Probability.FiniteProbability

namespace NuSeal
open scoped BigOperators

/-- Algebraic response of the oriented single-coordinate experiment. Equal
payload bits return a fair coin; reverse orientation complements the test. -/
noncomputable def orientedResponse (left right challenge : Bool) (accept : Bool → ℝ) : ℝ :=
  if left = right then 1 / 2 else if left then 1 - accept challenge else accept challenge

theorem oriented_coordinate_gap (left right : Bool) (accept : Bool → ℝ) :
    orientedResponse left right true accept - orientedResponse left right false accept =
      accept right - accept left := by
  cases left <;> cases right <;> simp [orientedResponse]

/-- Finite telescoping has exactly its two declared endpoints. -/
theorem finite_telescope (x : Nat → ℝ) (n : Nat) :
    ∑ j ∈ Finset.range n, (x (j + 1) - x j) = x n - x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem finite_hybrid_loss (x error : Nat → ℝ) (n : Nat)
    (hstep : ∀ j < n, |x (j + 1) - x j| ≤ error j) :
    |x n - x 0| ≤ ∑ j ∈ Finset.range n, error j := by
  rw [← finite_telescope]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  exact Finset.sum_le_sum fun j hj => hstep j (Finset.mem_range.mp hj)

/-- This is the averaging step after proving each oriented-coordinate law.
`endpoint` also certifies any padded dummy coordinates have no net effect.
It does not assume a separate inner decoding-correctness event. -/
theorem oriented_payload_gap (x : Nat → ℝ) (J : Nat)
    (decZero decOne baseZero baseOne advantage : ℝ)
    (hstart : x 0 = decZero) (hfinish : x J = decOne)
    (haverage : baseOne - baseZero =
      (∑ j ∈ Finset.range J, (x (j + 1) - x j)) / J)
    (hadvantage : advantage = (decOne - decZero) / 2) :
    baseOne - baseZero = 2 * advantage / J := by
  rw [finite_telescope, hstart, hfinish] at haverage
  rw [haverage, hadvantage]
  ring

end NuSeal
