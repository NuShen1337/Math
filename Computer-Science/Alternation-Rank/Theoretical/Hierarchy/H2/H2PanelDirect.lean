import Theoretical.Hierarchy.H2.H2PanelCompile
import Theoretical.Hierarchy.H2.H2PanelSeparation

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Panel.Trainer

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks BinarySumCheckField

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound slots width adviceTapeCount

noncomputable section

variable {A : PolynomialSATBatchDecision} {n b : Nat}

open Family BinaryResidue.Uniform

variable (A) (P : Polynomial Nat) (M : Generator)
variable {Z : Type} {s : Z → List Bool} {N : Z → Nat}

theorem anchor_timed (hn : Counts s N)
    (k : ∀ z, Fin (positions A (N z))) (hk : Counts s (fun z => (k z).val)) :
    Writes s (fun z => BinaryResidue.Uniform.coeffs (anchor (A := A) (k z))) := by
  let ji := fun z => (finProdFinEquiv.symm (k z) :
    Fin (degree (N z) + 1) × Fin (arity (N z) * block A (N z)))
  obtain ⟨hh, size, _, _, hp⟩ := UniformLine.parameters hn
  have loc := hk.div (hh.mul ((repeats_writer hn).mul (slots_writer A (limit_writer hn))))
  have nodes := selected_nodes hn (parity_constraints_writer hn).degree
  have nodeBits := nodes.pull (fun z => ⟨z, (ji z).1⟩) (loc.unary.append (Writes.input s))
  have pos (z) : 0 < selectedParityFieldWidth (N z) := width_pos _ _
  have inv := inverse_writer (x := fun z => node A (k z)) hh size pos hp nodeBits
  refine inv.eq fun z => ?_
  unfold anchor shift
  simp only [Equiv.coe_addRight, zero_add]

/-- When training time is charged per slot, compute its matching
displacement directly. Only the length-dependent parameter is supplied as advice. -/
def direct : Family A where
  bits := P.eval
  length hn := hn.eval P
  generate _ a k q v :=
    let u := move (anchor (A := A) k) (restore A k v)
    (offsets A).generate _ (train A P M a u) k q v
  timed := by
    intro X s N hn x hx r hr i hi k hk a ha
    have raw := restore_writer A hn k hk _ (Family.tape_writer A hn x hx r hr i hi k hk)
    have shifted := move_timed hn (fun z => anchor (A := A) (k z)) (anchor_timed A hn k hk) _ raw
    have table := train_timed A P M hn a ha _ shifted
    exact (offsets A).timed hn x hx r hr i hi k hk _ table

theorem loss_exact (a : Params P n) :
    eventCount _ (lost A P M a) =
      eventCount (Index A n) (fun z => (∃ w, valid A z w) ∧ ¬ (direct A P M).covers a z) := by
  rw [← loss_total A P M a]
  refine congrArg (eventCount _) (funext fun z => propext ?_)
  rw [loss_eq]
  simp only [Family.covers, Family.propose, direct, restore_reference]

variable {A}

theorem realize_direct (G : Family A) :
    ∃ (P : Polynomial Nat) (M : Generator), ∀ n, ∀ a : G.Key n, ∃ p : Params P n,
      ∀ z : Index A n, (direct A P M).covers p z ↔ G.covers a z := by
  obtain ⟨Q, T, compiled⟩ := compile G
  refine ⟨Q, T, fun n a => ?_⟩
  obtain ⟨p, correct⟩ := compiled n a
  refine ⟨p, fun z => ?_⟩
  have eq : (direct A Q T).propose (fun _ => true) z.1 z.2 p =
      G.propose (fun _ => true) z.1 z.2 a := by
    simp only [Family.propose, direct, restore_reference, correct]
    exact predictions_match G a z
  unfold Family.covers
  rw [eq]

open Pinned

/-- On the very machine where a fixed vector of offsets can fail
exponentially often, one parameter suffices to serve all the added
SAT queries. No training labels are supplied. -/
theorem parity_pinned_direct (h : InBPPNPBatch BitOracleCount.parityLanguage) :
    ∃ (B : PolynomialSATBatchDecision) (Q : Polynomial Nat) (T : Generator), Accurate B ∧
      (∀ n (a : (offsets B).Key n),
        2 ^ n * eventCount (Sample B n) (fun u => (offsets B).covers a (u, firstSlot B n)) ≤
          Fintype.card (Sample B n)) ∧
      ∀ n, ∃ p : Params Q n, ∀ (u : Sample B n) (j : Fin (degree n + 1))
        (i : Fin (arity n)) (s : Fin (copies n)), (direct B Q T).covers p (u, slot B j i s) := by
  obtain ⟨B, acc, _, _, _, starts⟩ := H2Closure.parity_pinned_batch h
  obtain ⟨Q, T, ok⟩ := realize_direct (withCoins (Family.sampled B))
  refine ⟨B, Q, T, acc, fun n a => blind_bound starts (blind_offsets starts n) a, fun n => ?_⟩
  obtain ⟨p, hp⟩ := ok n (fun _ => false)
  exact ⟨p, fun u j i s => (hp _).mpr
    (covers_slot (Family.sampled B) starts _ u j i s)⟩

/-- The error allowance for a trainer used once per slot is independent
of the number of displacements. One parameter is used for the entire row. -/
theorem advice_of_training (acc : Accurate A) (cut : Nat)
    (ok : ∀ n, cut ≤ n → ∃ a : Params P n,
      4 * eventCount _ (lost A P M a) ≤ Fintype.card (Sample A n)) :
    H2Closure.DeterministicAdvice BitOracleCount.parityLanguage := by
  let G := direct A P M
  apply H2Closure.advice_of_eventual_coverage G acc 1 cut
  intro n ge
  obtain ⟨a, ha⟩ := ok n ge
  rw [loss_exact] at ha
  rw [eval_one]
  obtain ⟨bank, eq⟩ := H2Lowness.table_onto_bits 1 (G.bits n) (fun _ => a)
  refine ⟨bank, le_trans (Nat.mul_le_mul_left 4 (eventCount_mono ?_)) ha⟩
  intro z miss
  refine ⟨miss.1, fun yes => miss.2 ⟨0, ?_⟩⟩
  rw [eq]
  exact yes

theorem h2_of_training (h : InBPPNPBatch BitOracleCount.parityLanguage)
    (acc : Accurate A) (cut : Nat)
    (ok : ∀ n, cut ≤ n → ∃ a : Params P n,
      4 * eventCount _ (lost A P M a) ≤ Fintype.card (Sample A n)) :
    H2Closure.H2Collapse :=
  H2Closure.h2_collapse_npsv h (advice_of_training P M acc cut ok).npsv

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Panel.Trainer
