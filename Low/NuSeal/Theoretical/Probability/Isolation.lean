import Theoretical.Probability.FiniteProbability

open scoped BigOperators

namespace NuSeal
namespace FiniteRealLaw

variable {Ω I A B : Type*} [Fintype Ω] [Fintype I] [Fintype A] [Fintype B]

/-- P10's pointwise integer bound. Integrality is essential: the right side
is at most zero away from the singleton count. -/
theorem singleton_indicator_lower_bound (z : ℕ) :
    (z : ℝ) - (z : ℝ) * ((z : ℝ) - 1) ≤
      indicator (fun n : ℕ => n = 1) z := by
  rcases z with _ | z
  · norm_num [indicator]
  rcases z with _ | z
  · norm_num [indicator]
  · have hz : 0 ≤ (z : ℝ) := Nat.cast_nonneg z
    have hne : z + 1 + 1 ≠ 1 := by omega
    rw [indicator_of_false (G := fun n : ℕ => n = 1) hne]
    push_cast
    nlinarith

/-- The integer second-moment argument before the numerical interval estimate. -/
theorem singleton_probability_ge_mean_sub_factorial_moment
    (law : FiniteRealLaw Ω) (Z : Ω → ℕ) :
    law.expect (fun ω => (Z ω : ℝ)) -
        law.expect (fun ω => (Z ω : ℝ) * ((Z ω : ℝ) - 1)) ≤
      law.prob (fun ω => Z ω = 1) := by
  have h := law.expect_mono (fun ω => singleton_indicator_lower_bound (Z ω))
  rw [expect_sub] at h
  exact h

/-- The exact scalar estimate used for the isolation interval. -/
theorem isolation_moment_interval (m : ℝ) (hlow : 1 / 4 ≤ m)
    (hhigh : m ≤ 1 / 2) : (3 / 16 : ℝ) ≤ m - m ^ 2 := by
  have hprod : 0 ≤ (m - 1 / 4) * (3 / 4 - m) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- P10 for an actual normalized finite real law. The factorial second moment
and first moment are both expectations under the same full law. -/
theorem singleton_isolation_probability (law : FiniteRealLaw Ω) (Z : Ω → ℕ)
    (m : ℝ) (hlow : 1 / 4 ≤ m) (hhigh : m ≤ 1 / 2)
    (hmean : law.expect (fun ω => (Z ω : ℝ)) = m)
    (hmoment : law.expect (fun ω => (Z ω : ℝ) * ((Z ω : ℝ) - 1)) ≤ m ^ 2) :
    (3 / 16 : ℝ) ≤ law.prob (fun ω => Z ω = 1) := by
  have h := law.singleton_probability_ge_mean_sub_factorial_moment Z
  rw [hmean] at h
  have hm := isolation_moment_interval m hlow hhigh
  linarith

/-- Uniform expectation is exactly the arithmetic mean, including every menu
slot, irrespective of which slots are useful. -/
theorem uniform_expect [Nonempty I] (f : I → ℝ) :
    (uniform I).expect f = (∑ i, f i) / (Fintype.card I : ℝ) := by
  simp only [expect, uniform, ← Finset.mul_sum, div_eq_mul_inv]
  ring

/-- A single useful slot in a uniform finite menu pays only the reciprocal
menu length. Each slot selects its own arbitrary conditional law `K i`;
no independence between menu choice, output, and success is assumed. -/
theorem uniform_menu_probability_lower_bound [Nonempty I]
    (K : I → FiniteRealLaw Ω) (Success : I → Ω → Prop)
    (good : I) (rate : ℝ) (hgood : rate ≤ (K good).prob (Success good)) :
    rate / (Fintype.card I : ℝ) ≤
      ((uniform I).joint K).prob (fun out => Success out.1 out.2) := by
  classical
  rw [prob_joint, uniform_expect]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact le_trans hgood (Finset.single_le_sum
    (fun i _ => (K i).prob_nonneg (Success i)) (Finset.mem_univ good))

/-- The two pieces of P10 composed: one second-moment-good menu slot gives
isolation probability at least `3 / (16 * L)`, where `L` is the menu cardinality.
All other slots remain in the full experiment. -/
theorem uniform_menu_isolation_probability [Nonempty I]
    (K : I → FiniteRealLaw Ω) (Z : I → Ω → ℕ) (good : I)
    (m : ℝ) (hlow : 1 / 4 ≤ m) (hhigh : m ≤ 1 / 2)
    (hmean : (K good).expect (fun ω => (Z good ω : ℝ)) = m)
    (hmoment : (K good).expect
      (fun ω => (Z good ω : ℝ) * ((Z good ω : ℝ) - 1)) ≤ m ^ 2) :
    (3 : ℝ) / (16 * (Fintype.card I : ℝ)) ≤
      ((uniform I).joint K).prob (fun out => Z out.1 out.2 = 1) := by
  have hgood := singleton_isolation_probability (K good) (Z good) m
    hlow hhigh hmean hmoment
  have h := uniform_menu_probability_lower_bound K (fun i ω => Z i ω = 1)
    good (3 / 16) hgood
  simpa only [div_div] using h

/-- Extensionality is mathematical equality of every outcome weight. -/
theorem ext_weights {μ ν : FiniteRealLaw A} (h : μ.weight = ν.weight) : μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

/-- Any finite bijection pushes the full uniform law to the full uniform law.
This is equality of laws, not only equality for a selected test. -/
theorem uniform_map_equiv [Nonempty A] [Nonempty B] (e : A ≃ B) :
    (uniform A).map e = uniform B := by
  classical
  apply ext_weights
  funext b
  change (∑ a, if e a = b then (Fintype.card A : ℝ)⁻¹ else 0) =
    (Fintype.card B : ℝ)⁻¹
  rw [← Fintype.card_congr e]
  simp only [← Equiv.eq_symm_apply]
  simp

/-- A bitwise XOR mask, executable at every length, including zero. -/
def xorMask {length : ℕ} (w η : Fin length → Bool) : Fin length → Bool :=
  fun i => Bool.xor (w i) (η i)

/-- Applying the same XOR mask twice returns the original word. -/
theorem xorMask_involutive {length : ℕ} (w : Fin length → Bool) :
    Function.Involutive (xorMask w) := by
  intro η
  funext i
  simp only [xorMask]
  cases w i <;> cases η i <;> rfl

/-- The exact self-inverse permutation induced by a fixed hidden witness. -/
def xorMaskEquiv {length : ℕ} (w : Fin length → Bool) :
    (Fin length → Bool) ≃ (Fin length → Bool) where
  toFun := xorMask w
  invFun := xorMask w
  left_inv := xorMask_involutive w
  right_inv := xorMask_involutive w

/-- P11: a uniform mask turns any fixed word into an exactly uniform word.
The fixed word need not be known or sampled by the algorithm. -/
theorem uniform_xorMask {length : ℕ} (w : Fin length → Bool) :
    (uniform (Fin length → Bool)).map (xorMask w) = uniform (Fin length → Bool) :=
  uniform_map_equiv (xorMaskEquiv w)

/-- Exact mask averaging for arbitrary real tests and all fixed words. -/
theorem uniform_xorMask_expect {length : ℕ} (w : Fin length → Bool)
    (test : (Fin length → Bool) → ℝ) :
    (uniform (Fin length → Bool)).expect (fun η => test (xorMask w η)) =
      (uniform (Fin length → Bool)).expect test := by
  rw [← expect_map, uniform_xorMask]

/-- Exact mask averaging also holds for every event. -/
theorem uniform_xorMask_prob {length : ℕ} (w : Fin length → Bool)
    (G : (Fin length → Bool) → Prop) :
    (uniform (Fin length → Bool)).prob (fun η => G (xorMask w η)) =
      (uniform (Fin length → Bool)).prob G := by
  rw [← prob_map, uniform_xorMask]

end FiniteRealLaw
end NuSeal
