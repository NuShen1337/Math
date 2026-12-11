import Theoretical.Quantum.VariableInstrumentBudget
import Theoretical.Quantum.QuantumRoundBounds

open scoped BigOperators

namespace NPOracle.QuantumQuery.VariableInstrumentBitPlan

open OrderedAdversary

variable {E B : Type} [Fintype E] [Nonempty E] [Fintype B] {a : Nat}

/-- The weighted adversary lower bound for a measured protocol with a
path budget. Padding gives the factor r times log of the path budget. -/
theorem adversary_round_lower_of_path_budget (P : VariableInstrumentBitPlan E B a)
    {r m : Nat} {ε : ℝ} (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hbudget : ∀ h : Fin r → E, P.pathBudget h ≤ m)
    (hs : ∀ i : Fin (a + 1), 1 - ε ≤ P.historyProbability r i
      (fun h b => P.output r h b = parityLabel i)) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * initialWeight a / (4 * (Real.pi + 1)) ≤
      (r : ℝ) * Real.logb 2 ((m : ℝ) + 1) := by
  obtain ⟨D, finite, Q, _, hQ⟩ := defer_with_path_budget P r m hbudget
  let _ : Fintype D := finite
  have h := bit_mixture_adversary_lower (Ω := Unit) (r := r) (fun _ => Q) (fun _ => 1)
    (fun _ => zero_le_one) (by simp) ε hε hhalf (fun i => by
      simp only [Fintype.sum_unique, one_mul, hQ]
      exact hs i)
  have he : (∑ t ∈ Finset.range r, (Nat.clog 2 (stoppedWidth (fun _ => m) r t + 1) : ℝ)) =
      (r : ℝ) * (Nat.clog 2 (m + 1) : ℝ) := by
    calc
      _ = ∑ _ ∈ Finset.range r, (Nat.clog 2 (m + 1) : ℝ) :=
        Finset.sum_congr rfl fun t ht => by simp [stoppedWidth, Finset.mem_range.mp ht]
      _ = _ := by simp
  rw [he] at h
  have hlog := mul_le_mul_of_nonneg_left (clog_le_twice_logb m) (Nat.cast_nonneg r)
  calc
    _ = ((1 - 2 * Real.sqrt (ε * (1 - ε))) * initialWeight a / (2 * (Real.pi + 1))) / 2 := by
      rw [div_div]
      congr 1
      ring
    _ ≤ ((r : ℝ) * (Nat.clog 2 (m + 1) : ℝ)) / 2 := div_le_div_of_nonneg_right h (by norm_num)
    _ ≤ _ := by linarith

end NPOracle.QuantumQuery.VariableInstrumentBitPlan
