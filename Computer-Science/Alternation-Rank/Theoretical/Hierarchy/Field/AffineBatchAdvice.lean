import Theoretical.Hierarchy.Field.AffineBatchAdviceModel
import Theoretical.Hierarchy.Field.AffineLocalArithmetization
import Theoretical.Machines.Core.FixedBatchAdvice

open scoped BigOperators Polynomial

namespace NPOracle.LocalArithmetization

open BatchAdvice FiniteConcentration

variable {F Tape Q : Type} [Field F] [Fintype F] [Fintype Tape] {n d q : Nat}

/-- Each individual primitive query in the flattened single batch has
the same law at every original input. -/
theorem affine_batch_slot_marginal (nodes : Fin (d + 1) → F) (hnonzero : ∀ j, nodes j ≠ 0)
    (queries : Fin (d + 1) → (Fin n → F) → Tape → Fin q → Q)
    (x y : Fin n → F) (slot : Fin ((d + 1) * q)) (event : Q → Prop) :
    eventCount ((Fin n → F) × Tape) (fun sample => event (affineBatchQueries nodes queries x sample slot)) =
      eventCount ((Fin n → F) × Tape) (fun sample => event (affineBatchQueries nodes queries y sample slot)) := by
  let pair : Fin (d + 1) × Fin q := finProdFinEquiv.symm slot
  let selected (u : Fin n → F) (tape : Tape) := queries pair.1 u tape pair.2
  exact (affine_query_marginal x (nodes pair.1) (hnonzero pair.1) selected event).trans
    (affine_query_marginal y (nodes pair.1) (hnonzero pair.1) selected event).symm

omit [Fintype F] [Fintype Tape] in
/-- In the flattened batch, the actual answer function supplies exactly
the same local results as running the point simulators separately. -/
theorem affine_batch_true_answers (nodes : Fin (d + 1) → F)
    (queries : Fin (d + 1) → (Fin n → F) → Tape → Fin q → Q)
    (respond : Fin (d + 1) → (Fin n → F) → Tape → (Fin q → Bool) → F)
    (readBit : F → Bool) (answer : Q → Bool) (x : Fin n → F) (sample : (Fin n → F) × Tape) :
    affineBatchOut nodes respond readBit x sample (fun slot => answer (affineBatchQueries nodes queries x sample slot)) =
      readBit (recoverFromLine nodes (fun j u tape => respond j u tape (fun pos => answer (queries j u tape pos)))
        x sample.1 sample.2) := by
  simp [affineBatchOut, affineBatchQueries, recoverFromLine]

private theorem correct_score_mean {A : Type} [Fintype A] [Nonempty A]
    (label : Bool) (out : A → Bool) :
    uniformMean (fun a => if out a = label then 1 else 0) =
      1 - (eventCount A (fun a => out a ≠ label) : ℝ) / Fintype.card A := by
  classical
  rw [← uniformPrior_event]
  have hs (a : A) : (if out a = label then (1 : ℝ) else 0) = 1 - (if out a ≠ label then 1 else 0) := by
    by_cases h : out a = label <;> simp [h]
  simp_rw [uniformMean, hs, mul_sub, mul_one, Finset.sum_sub_distrib, uniformPrior_total]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : out a = label <;> simp [h]

/-- The entire affine reduction followed by the fixed-advice construction.
Both output bits use the same tapes and YES threshold, independently of
the original input. The tests compare against the true primitive queries
in the flattened single batch. -/
theorem affine_batch_certifies_both {Input : Type} [Fintype Input] [Nonempty Tape]
    (inputBits q : Nat) (hq : 0 < q) (hin : Fintype.card Input ≤ 2 ^ inputBits)
    (cs : List Constraint) (witnessSlots : Nat) (embed : Input → (Fin n → F))
    (nodes : Fin (degreeBound cs + 1) → F) (hnodes : Function.Injective nodes)
    (hnonzero : ∀ j, nodes j ≠ 0)
    (queries : Fin (degreeBound cs + 1) → (Fin n → F) → Tape → Fin q → Q)
    (respond : Fin (degreeBound cs + 1) → (Fin n → F) → Tape → (Fin q → Bool) → F)
    (readBit : F → Bool) (answer : Q → Bool) (errors : Nat)
    (herror : ∀ j u, eventCount Tape
      (fun tape => respond j u tape (fun pos => answer (queries j u tape pos)) ≠ inputValue cs witnessSlots u) ≤ errors)
    (hbudget : (100 * (degreeBound cs + 1) * errors) ≤ Fintype.card Tape) :
    let t := adviceTapeCount inputBits ((degreeBound cs + 1) * q)
    ∃ (tapes : Fin t → ((Fin n → F) × Tape)) (threshold : Nat), ∀ x guess,
      (∃ checked : Fin t → Fin ((degreeBound cs + 1) * q) → Bool,
        truthful (fun i slot => answer (affineBatchQueries nodes queries (embed x) (tapes i) slot)) checked ∧
        threshold ≤ yesCount checked ∧
        t < 2 * correctCount (fun i => affineBatchOut nodes respond readBit (embed x) (tapes i)) checked guess) ↔
      guess = readBit (inputValue cs witnessSlots (embed x)) := by
  let Ω := (Fin n → F) × Tape
  let label (x : Input) := readBit (inputValue cs witnessSlots (embed x))
  let actual (x : Input) (sample : Ω) (slot : Fin ((degreeBound cs + 1) * q)) :=
    answer (affineBatchQueries nodes queries (embed x) sample slot)
  let out (x : Input) (sample : Ω) := affineBatchOut nodes respond readBit (embed x) sample
  have hmarginal : ∀ x y slot, eventCount Ω (fun sample => actual x sample slot = true) =
      eventCount Ω (fun sample => actual y sample slot = true) := fun x y slot =>
    affine_batch_slot_marginal nodes hnonzero queries (embed x) (embed y) slot (fun query => answer query = true)
  have hcorrect (x : Input) : (99 / 100 : ℝ) ≤ uniformMean (boundedScore label actual out x) := by
    let response (j : Fin (degreeBound cs + 1)) (u : Fin n → F) (tape : Tape) :=
      respond j u tape (fun pos => answer (queries j u tape pos))
    have herr : eventCount Ω (fun sample => out x sample (actual x sample) ≠ label x) ≤
        (degreeBound cs + 1) * Fintype.card (Fin n → F) * errors := by
      refine (eventCount_mono (fun sample hbad => ?_)).trans
        (affine_reconstruction_error cs witnessSlots nodes hnodes hnonzero response errors herror (embed x))
      intro hvalue
      exact hbad ((affine_batch_true_answers nodes queries respond readBit answer (embed x) sample).trans
        (congrArg readBit hvalue))
    have hscaled : 100 * eventCount Ω (fun sample => out x sample (actual x sample) ≠ label x) ≤
        Fintype.card Ω := by
      refine (Nat.mul_le_mul_left _ herr).trans ?_
      rw [Fintype.card_prod]
      convert Nat.mul_le_mul_left (Fintype.card (Fin n → F)) hbudget using 1
      ring
    have hpos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
    have hprob : (eventCount Ω (fun sample => out x sample (actual x sample) ≠ label x) : ℝ) /
        Fintype.card Ω ≤ 1 / 100 := by
      apply (div_le_iff₀ hpos).mpr
      have hh : 100 * (eventCount Ω (fun sample => out x sample (actual x sample) ≠ label x) : ℝ) ≤
          Fintype.card Ω := by exact_mod_cast hscaled
      linarith
    change (99 / 100 : ℝ) ≤ uniformMean (fun sample =>
      if out x sample (actual x sample) = label x then 1 else 0)
    rw [correct_score_mean]
    linarith
  exact fixed_advice_certifies_both inputBits _ (by positivity) hin label actual out hmarginal hcorrect

end NPOracle.LocalArithmetization
