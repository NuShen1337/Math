import Theoretical.Hierarchy.H2.H2DynamicCoverage

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound selectedParityFieldWidth slots width adviceTapeCount

noncomputable section

variable {b : Nat}

namespace Family

variable {A : PolynomialSATBatchDecision} {n : Nat} (G : Family A)

/-- On a complete mask the responding algorithm attains every threshold
attainable by any certificate, provided the row votes for the true bit. -/
theorem dominates (bank : G.Bank n b) (r : Tapes A n) (x : Transcript n) (t : Tag A n)
    (cover : ∀ i, G.mask x (r i) bank = honest A x (r i))
    (good : ¬ G.fails bank x r) (pass : ∃ g ev, check A n x (r, t) g ev = true) :
    check A n x (r, t) (wordCircuitParity (List.ofFn x)) (G.response x (r, t) bank) = true := by
  apply (G.good_response x bank (r, t) good).2.mpr
  obtain ⟨g, ⟨m, y⟩, ok⟩ := pass
  let Q := fun i k => paddedCircuit (width A (limit n)) (occurrence A n x (r i) k)
  let out := fun i => prediction A n x (r i)
  have sub := ((check_sat_certificate_iff Q out t.val g m).mp ⟨y, ok⟩).1
  have le : t.val ≤ countBits (fun j : Fin (trials A n * positions A n) =>
      m (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) := by
    simp only [check, checkSATCertificates, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1.2
  refine le.trans ?_
  rw [countBits, countBits, List.sum_ofFn, List.sum_ofFn]
  refine Finset.sum_le_sum fun j _ => ?_
  let ij : Fin (trials A n) × Fin (positions A n) := finProdFinEquiv.symm j
  have h : m ij.1 ij.2 = true → G.mask x (r ij.1) bank ij.2 = true := by
    rw [cover]
    exact sub _ _
  change (if m ij.1 ij.2 then 1 else 0) ≤ if G.mask x (r ij.1) bank ij.2 then 1 else 0
  by_cases hv : m ij.1 ij.2 = true
  · simp [hv, h hv]
  · simp [hv]

def wins (bank : G.Bank n b) (t : Tag A n) (r : Tapes A n) :=
  let x : Transcript n := fun _ => true
  check A n x (r, t) (wordCircuitParity (List.ofFn x)) (G.response x (r, t) bank) = true

/-- On the reference input, loss of acceptance has two causes. A vote
can fail, or some row can omit a satisfiable occurrence. -/
theorem search_bound (acc : Accurate A) (bank : G.Bank n b) (t : Tag A n)
    (small : 4 * eventCount _ (G.leftOver bank) ≤ Fintype.card (Sample A n)) :
    eventCount _ (supported A t) ≤ eventCount _ (G.wins bank t) +
      eventCount _ (fun r => ∃ x, G.fails bank x r) +
      eventCount (Tapes A n) (fun r => ∃ i, G.missed (fun _ => true) bank (r i)) ∧
    3 * eventCount _ (fun r => ∃ x, G.fails bank x r) ≤ Fintype.card (Tapes A n) := by
  classical
  refine ⟨?_, G.simultaneous acc bank small⟩
  let bad := fun r => ∃ x, G.fails bank x r
  let lost := fun r : Tapes A n => ∃ i, G.missed (fun _ => true) bank (r i)
  have sub (r) (h : supported A t r) (hb : ¬ bad r) (hl : ¬ lost r) : G.wins bank t r :=
    G.dominates bank r (fun _ => true) t
      (fun i => Classical.byContradiction fun e => hl ⟨i, e⟩)
      (fun e => hb ⟨_, e⟩) h
  change _ ≤ _ + eventCount _ bad + eventCount _ lost
  simp only [eventCount, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases h : supported A t r
  · by_cases hb : bad r
    · simp [h, hb]; omega
    by_cases hl : lost r
    · simp [h, hl]
    simp [h, hb, hl, sub r h hb hl]
  · simp [h]

/-- A 2/3 threshold promise yields at least 1/6 success on actual tapes
if the expected number of uncovered slots is at most the error budget. -/
theorem search_success (acc : Accurate A) (bank : G.Bank n b) (t : Tag A n)
    (high : 2 * Fintype.card (Tapes A n) ≤ 3 * eventCount _ (supported A t))
    (rare : 6 * (trials A n + degree n + 1) * eventCount _ (G.leftOver bank) ≤
      Fintype.card (Sample A n)) :
    Fintype.card (Tapes A n) ≤ 6 * eventCount _ (G.wins bank t) := by
  have mul (a d z N : Nat) (h : 6 * (a + d + 1) * z ≤ N) :
      4 * ((d + 1) * z) ≤ N ∧ 6 * (a * z) ≤ N := by
    constructor <;> nlinarith
  obtain ⟨h₁, h₂⟩ := mul _ _ _ _ rare
  have small : 4 * eventCount _ (G.leftOver bank) ≤ Fintype.card (Sample A n) :=
    (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans h₁
  have missed := G.missed_le (fun _ => true) bank
  have h₃ := (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left (trials A n) missed)).trans h₂
  obtain ⟨le, bd⟩ := G.search_bound acc bank t small
  have miss : 6 * eventCount (Tapes A n) (fun r => ∃ i, G.missed (fun _ => true) bank (r i)) ≤
      Fintype.card (Tapes A n) := by
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Sample A n))
    rw [mul_assoc, mul_comm (Fintype.card (Tapes A n))]
    refine (Nat.mul_le_mul_left _ (any_bound (trials A n) (G.missed (fun _ => true) bank))).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ h₃
  have arith (a b c d N : Nat) (h : 2 * N ≤ 3 * a) (e : a ≤ b + c + d)
      (f : 3 * c ≤ N) (g : 6 * d ≤ N) : N ≤ 6 * b := by omega
  exact arith _ _ _ _ _ high le bd miss

/-- Only residuals reached in a polynomial number of rounds are tested.
The same key must work on an inverse-polynomial fraction of the residual. -/
def rate (n p : Nat) :=
  ∀ k, k ≤ p * scale A n * positions A n → ∀ bank : G.Bank n k,
    Fintype.card (Sample A n) < scale A n * eventCount _ (G.leftOver bank) →
    ∃ a, eventCount _ (G.leftOver bank) ≤
      p * eventCount _ (fun z => G.leftOver bank z ∧ G.covers a z)

private theorem extend_bank (bank : G.Bank n b) (y : G.Key n) :
    ∃ next : G.Bank n (b + 1), eventCount _ (G.leftOver next) +
      eventCount _ (fun z => G.leftOver bank z ∧ G.covers y z) =
        eventCount _ (G.leftOver bank) := by
  classical
  obtain ⟨next, eq⟩ := H2Lowness.table_onto_bits (b+1) (G.bits n)
    (Fin.cons y (readTable bank))
  refine ⟨next, ?_⟩
  have iff (z) : G.leftOver next z ↔ G.leftOver bank z ∧ ¬ G.covers y z := by
    simp only [leftOver, eq, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
    tauto
  simp only [eventCount, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : G.leftOver bank z <;> by_cases hy : G.covers y z <;> simp [iff, h, hy]

/-- Greedy selection with an absolute lower bound on the number
of new hits until the required error budget is reached. -/
theorem build_budget (cost budget : Nat)
    (advance : ∀ j, j ≤ cost * positions A n → ∀ bank : G.Bank n j,
      Fintype.card (Sample A n) < budget * eventCount _ (G.leftOver bank) →
      ∃ a, Fintype.card (Sample A n) ≤
        cost * eventCount _ (fun z => G.leftOver bank z ∧ G.covers a z))
    (k : Nat) (large : cost * positions A n < k) :
    ∃ bank : G.Bank n k,
      budget * eventCount _ (G.leftOver bank) ≤ Fintype.card (Sample A n) := by
  let N := Fintype.card (Sample A n)
  let C := cost
  let q := positions A n
  have step (i : Nat) : ∃ bank : G.Bank n i,
      budget * eventCount _ (G.leftOver bank) ≤ N ∨
      i * N + C * eventCount _ (G.leftOver bank) ≤ C * q * N := by
    induction i with
    | zero =>
      refine ⟨fun _ => false, Or.inr ?_⟩
      have bound := eventCount_le_card (G.leftOver (n := n) (b := 0) (fun _ => false))
      rw [Fintype.card_prod, Fintype.card_fin] at bound
      rw [zero_mul, zero_add, mul_assoc C q N, mul_comm q N]
      exact Nat.mul_le_mul_left C bound
    | succ i ih =>
      obtain ⟨bank, ok⟩ := ih
      by_cases h : budget * eventCount _ (G.leftOver bank) ≤ N
      · obtain ⟨next, he⟩ := G.extend_bank bank (fun _ => false)
        exact ⟨next, Or.inl ((Nat.mul_le_mul_left _ (Nat.le.intro he)).trans h)⟩
      have prev := ok.resolve_left h
      have bound : i ≤ C * q := Nat.le_of_mul_le_mul_right
        ((Nat.le_add_right _ _).trans prev) Fintype.card_pos
      obtain ⟨y, hy⟩ := advance i bound bank (lt_of_not_ge h)
      obtain ⟨next, he⟩ := G.extend_bank bank y
      have drop : N ≤ C * eventCount _ (fun z => G.leftOver bank z ∧ G.covers y z) := hy
      refine ⟨next, Or.inr ?_⟩
      rw [← he, mul_add] at prev
      rw [Nat.succ_mul]
      omega
  obtain ⟨bank, h⟩ := step k
  refine ⟨bank, h.resolve_right ?_⟩
  have neg : C * q * N < k * N := Nat.mul_lt_mul_of_pos_right large Fintype.card_pos
  omega

theorem build_bank {p : Nat} (prog : G.rate n p) (k : Nat)
    (large : p * scale A n * positions A n < k) :
    ∃ bank : G.Bank n k,
      scale A n * eventCount _ (G.leftOver bank) ≤ Fintype.card (Sample A n) := by
  refine G.build_budget (p * scale A n) (scale A n) ?_ k large
  intro j hj bank h
  obtain ⟨a, ha⟩ := prog j hj bank h
  refine ⟨a, ?_⟩
  rw [mul_comm p, mul_assoc]
  exact h.le.trans (Nat.mul_le_mul_left _ ha)

end Family
end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search
