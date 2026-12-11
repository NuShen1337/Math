import Theoretical.Quantum.PosetQueryEquivalence

open scoped BigOperators

namespace NPOracle.QuantumQuery

variable {P : Type} [PartialOrder P] [OrderBot P] [Fintype P]

private theorem poset_rank_step (g : P → Bool) {x y : P} (hxy : x ≤ y) :
    posetAlternationRank g x + indicator (g x ≠ g y) 1 ≤ posetAlternationRank g y := by
  by_cases h : g x = g y
  · simpa [indicator, h] using poset_rank_mono g hxy
  · have hne : posetAlternationRank g x ≠ posetAlternationRank g y := by
      intro e
      apply h
      rw [poset_rank_parity g x, poset_rank_parity g y, e]
    have hlt := lt_of_le_of_ne (poset_rank_mono g hxy) hne
    simpa [indicator, h] using hlt

private theorem poset_chain_flips_le_rank (g : P → Bool) {k : Nat} {v : Fin (k + 1) → P}
    (hm : Monotone v) : posetChainFlips g v ≤ posetAlternationRank g (v (Fin.last k)) := by
  induction k with
  | zero => simp [posetChainFlips]
  | succ k ih =>
    let initialChain : Fin (k + 1) → P := v ∘ Fin.castSucc
    have hprefix := ih (v := initialChain) (hm.comp Fin.strictMono_castSucc.monotone)
    have hlast := poset_rank_step g (hm (Fin.castSucc_le_succ (Fin.last k)))
    rw [posetChainFlips, Fin.sum_univ_castSucc]
    change posetChainFlips g initialChain +
      indicator (g (v (Fin.last k).castSucc) ≠ g (v (Fin.last (k + 1)))) 1 ≤ _
    exact (Nat.add_le_add_right hprefix _).trans hlast

omit [PartialOrder P] [OrderBot P] [Fintype P] in
private theorem poset_chain_flips_of_alternating {g : P → Bool} {k : Nat} {v : Fin (k + 1) → P}
    (ha : ∀ j : Fin k, g (v j.castSucc) ≠ g (v j.succ)) : posetChainFlips g v = k := by
  simp [posetChainFlips, indicator, ha]

theorem poset_rank_chain_attains (g : P → Bool) (x : P) :
    ∃ (k : Nat) (v : Fin (k + 1) → P), v 0 = ⊥ ∧ v (Fin.last k) = x ∧ StrictMono v ∧
      posetChainFlips g v = posetAlternationRank g x := by
  obtain ⟨v, h0, hm, ha, hle⟩ := (poset_rank_spec g x).1
  let k := posetAlternationRank g x
  by_cases h : v (Fin.last k) = x
  · exact ⟨k, v, h0, h, hm, poset_chain_flips_of_alternating ha⟩
  · let w : Fin (k + 2) → P := Fin.lastCases x v
    refine ⟨k + 1, w, ?_, by simp [w], ?_, ?_⟩
    · change w ((0 : Fin (k + 1)).castSucc) = ⊥
      simpa only [w, Fin.lastCases_castSucc] using h0
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro j
      induction j using Fin.lastCases with
      | last =>
        simpa [w] using lt_of_le_of_ne hle h
      | cast j =>
        change w j.castSucc.castSucc < w j.succ.castSucc
        simpa only [w, Fin.lastCases_castSucc] using hm (Fin.castSucc_lt_succ (i := j))
    · have hlast : g (v (Fin.last k)) = g x := poset_rank_last_output g x h0 hm ha hle
      rw [posetChainFlips, Fin.sum_univ_castSucc]
      calc
        _ = posetChainFlips g v + indicator (g (v (Fin.last k)) ≠ g x) 1 := by
          congr 1
          · apply Finset.sum_congr rfl
            intro j _
            change indicator (g (w j.castSucc.castSucc) ≠ g (w j.succ.castSucc)) 1 = _
            simp only [w, Fin.lastCases_castSucc]
          · simp [w]
        _ = _ := by simp [poset_chain_flips_of_alternating ha, indicator, hlast]

/-- The local rank equals the maximum number of flips on arbitrary
increasing chains from bottom to x. A strict chain attains it. -/
theorem poset_rank_chain_exact (g : P → Bool) (x : P) :
    (∃ (k : Nat) (v : Fin (k + 1) → P), v 0 = ⊥ ∧ v (Fin.last k) = x ∧ StrictMono v ∧
      posetChainFlips g v = posetAlternationRank g x) ∧
    ∀ k (v : Fin (k + 1) → P), v 0 = ⊥ → v (Fin.last k) = x → Monotone v →
      posetChainFlips g v ≤ posetAlternationRank g x := by
  refine ⟨poset_rank_chain_attains g x, ?_⟩
  intro _ v _ he hm
  simpa only [he] using poset_chain_flips_le_rank g hm

/-- Some local rank attains the global alternation degree, which bounds every local rank. -/
theorem poset_alternation_degree_exact (g : P → Bool) :
    (∃ x, posetAlternationRank g x = posetAlternationDegree g) ∧
    ∀ x, posetAlternationRank g x ≤ posetAlternationDegree g := by
  refine ⟨?_, poset_rank_le_degree g⟩
  obtain ⟨v, h0, hm, hlabel⟩ := poset_maximal_alternating_chain g
  have ha (j : Fin (posetAlternationDegree g)) : g (v j.castSucc) ≠ g (v j.succ) := by
    have hstep : (j.succ.val % 2 == 1) = !(j.castSucc.val % 2 == 1) := by
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    rw [hlabel j.castSucc, hlabel j.succ, hstep]
    cases g ⊥ <;> cases (j.castSucc.val % 2 == 1) <;> decide
  refine ⟨v (Fin.last _), le_antisymm (poset_rank_le_degree g _) ?_⟩
  exact (poset_rank_spec g _).2 _ ⟨v, h0, hm, ha, le_rfl⟩

end NPOracle.QuantumQuery
