import Theoretical.Witness.OracleDiagonal
import Theoretical.Witness.WitnessBatches
import Paper.CompleteNegative

open scoped BigOperators

namespace NPOracle

namespace OracleDiagonal

theorem witnessPayload_answer {labels marks : Nat} (q : Nat)
    (hlabels : labels ≤ 2 ^ q) (hmarks : marks ≤ 2 ^ (4 * q))
    (active : Fin labels → Prop) (z : Witnesses labels marks) (bg : Oracle)
    (i : Fin labels) (j : Fin marks) :
    install q bg (witnessPayload q active z)
        (address q (binaryTranscript q i.val) (binaryTranscript (4 * q) j.val)) = true ↔
      Marked active z (i, j) := by
  classical
  rw [install_address, witnessPayload]
  rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
  constructor
  · rintro ⟨e, he, heq⟩
    obtain ⟨hi, hj⟩ := address_injective q heq
    have h₁ := congrArg binaryValue hi
    have h₂ := congrArg binaryValue hj
    rw [binaryValue_encode, binaryValue_encode, Nat.mod_eq_of_lt (i.isLt.trans_le hlabels),
      Nat.mod_eq_of_lt (e.isLt.trans_le hlabels)] at h₁
    rw [binaryValue_encode, binaryValue_encode, Nat.mod_eq_of_lt (j.isLt.trans_le hmarks),
      Nat.mod_eq_of_lt ((z e).isLt.trans_le hmarks)] at h₂
    have heq : i = e := Fin.ext h₁
    subst e
    exact ⟨he, Fin.ext h₂.symm⟩
  · rintro ⟨hi, hEq⟩
    exact ⟨i, hi, by rw [hEq]⟩

theorem branch_check_length_local (bound : Nat)
    (branches : List (Word × Bool) → Prop)
    (hbound : ∀ br, branches br → ∀ pair ∈ br, pair.1.length ≤ bound) :
    LengthLocal bound (fun O => ∃ br, branches br ∧ ∀ pair ∈ br, O pair.1 = pair.2) := by
  intro left right h
  apply propext
  constructor
  · rintro ⟨br, hb, he⟩
    exact ⟨br, hb, fun p hp => (h p.1 (hbound br hb p hp)).symm.trans (he p hp)⟩
  · rintro ⟨br, hb, he⟩
    exact ⟨br, hb, fun p hp => (h p.1 (hbound br hb p hp)).trans (he p hp)⟩

/-- Apply the finite lower bound at each fresh encoded layer and preserve
all the failures in one oracle. The hypotheses expose the actual per-layer
simulation and budget obligations for a uniform clocked machine family. -/
theorem classical_hidden_layer_diagonal
    (family : TrialFamily) {Tape : Type} [Fintype Tape] (prior : Tape → ℝ)
    (hp : ∀ t, 0 ≤ prior t) (hn : ∑ t, prior t = 1)
    (rounds queries budget : Nat → Nat → Nat)
    (plans : ∀ m q, Oracle → Tape →
      WitnessBatchPlan (2 ^ q - 1) (2 ^ (4 * q)) (rounds m q) (queries m q))
    (hbudget : ∀ m q bg i t z,
      (((plans m q bg t).tree.trace (fun question => question.answer (OrderedWitness.active i) z)).map
        WitnessQuestion.cost).sum ≤ budget m q)
    (hfaithful : ∀ m q bg i z,
      family.score m q (install q bg (witnessPayload q (OrderedWitness.active i) z)) =
        ∑ t, prior t * WitnessBatchPlan.correctness OrderedWitness.active (plans m q bg t) z i)
    (target : ℝ)
    (hsmall : ∀ m floor, ∃ q > floor,
      let a : Nat := 2 ^ q - 1
      let δ := min 1 ((a : ℝ) * budget m q / (2 ^ (4 * q) : Nat))
      let K := min a (balancedCapacity (rounds m q) (queries m q) - 1)
      (1 - δ) * WitnessBatchPlan.minimax a K + δ < target) :
    ∃ O : Oracle, ∀ m floor, ∃ q ≥ floor, family.score m q O < target := by
  apply length_local_diagonal
  intro m floor bg
  obtain ⟨q, hq, hsmall⟩ := hsmall m floor
  let a := 2 ^ q - 1
  have hbad : ∃ (i : Fin (a + 1)) (z : Witnesses a (2 ^ (4 * q))),
      family.score m q (install q bg (witnessPayload q (OrderedWitness.active i) z)) < target := by
    by_contra! hnone
    have hs (i : Fin (a + 1)) : target ≤
        ∑ t, prior t * ∑ z, uniformPrior (Witnesses a (2 ^ (4 * q))) z *
          WitnessBatchPlan.correctness OrderedWitness.active (plans m q bg t) z i := by
      have _ : Nonempty (Witnesses a (2 ^ (4 * q))) := ⟨fun _ => ⟨0, Nat.two_pow_pos _⟩⟩
      calc
        _ = ∑ z : Witnesses a (2 ^ (4 * q)), uniformPrior _ z * target := by
          rw [← Finset.sum_mul, uniformPrior_total _, one_mul]
        _ ≤ ∑ z : Witnesses a (2 ^ (4 * q)), uniformPrior _ z *
            (∑ t, prior t * WitnessBatchPlan.correctness OrderedWitness.active (plans m q bg t) z i) := by
          apply Finset.sum_le_sum
          intro z _
          rw [← hfaithful]
          exact mul_le_mul_of_nonneg_left (hnone i z) (uniformPrior_nonneg _)
        _ = _ := by
          simp only [Finset.mul_sum, mul_left_comm]
          exact Finset.sum_comm
    have hle := WitnessBatchPlan.hidden_batch_minimax prior hp hn (Nat.two_pow_pos (4 * q))
      (OrderedWitness.active (a := a)) (fun he _ hi => hi.trans_le he)
      (fun e => e.isLt) (plans m q bg) (budget m q) (hbudget m q bg) target hs
    exact hsmall.not_ge hle
  obtain ⟨i, z, hfail⟩ := hbad
  exact ⟨q, hq, install q bg (witnessPayload q (OrderedWitness.active i) z),
    install_preserves_prefix hq bg _, hfail⟩

end OracleDiagonal

end NPOracle
