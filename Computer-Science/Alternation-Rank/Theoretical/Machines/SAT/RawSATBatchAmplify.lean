import Theoretical.Machines.SAT.RawSATBatchRepeat
import Theoretical.Machines.SAT.RawSATBatchAmplifyModel
import Theoretical.Machines.SAT.RawSATBatchMachineTrace
import Theoretical.Machines.BitOracle.BitGeneratorCollect
import Theoretical.Machines.Core.FixedSuffixBlocks
import Theoretical.Machines.SAT.SATFrameMergeTotal
import Theoretical.Hierarchy.Advice.UnframedMajorityCompose
import Theoretical.Witness.WitnessProbability

namespace NPOracle.RawSATBatch

open Turing AdaptiveSATBlocks BitGeneratorSerial BitGeneratorCollect FixedSuffixSelectTM BitOracleTime
open ThresholdEncoding (unary)

private theorem ofFn_pairs {A : Type} {m n : Nat} (f : Fin m → Fin n → A) :
    (List.ofFn fun index : Fin (m * n) => f (finProdFinEquiv.symm index).1 (finProdFinEquiv.symm index).2) =
      (List.ofFn fun i => List.ofFn (f i)).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have position : (⟨i.val * n + j.val, by
      have h := Nat.add_lt_add_left j.isLt (i.val * n)
      have q := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at q
      omega⟩ : Fin (m * n)) = finProdFinEquiv (i, j) := by
    apply Fin.ext
    change i.val * n + j.val = j.val + n * i.val
    rw [Nat.mul_comm, Nat.add_comm]
  rw [position, Equiv.symm_apply_apply]

private noncomputable def beforeParts {coins slots : Nat} (sim : TimedSimulator coins slots) (k : Nat) :
    List SATQueryCertificate.Generator :=
  List.ofFn fun i : Fin (2 * k) => selectGenerator (blockMask coins i) sim.before

private noncomputable def afterParts {coins slots : Nat} (sim : TimedSimulator coins slots) (k : Nat) :
    List SATQueryCertificate.Generator :=
  List.ofFn fun i : Fin (2 * k) => selectGenerator (blockMask slots i ++ blockMask coins i) sim.after

private noncomputable def majorityGenerator : SATQueryCertificate.Generator where
  machine := UnframedMajorityTM.machine
  inputBool := rfl
  outputBool := rfl
  generate := UnframedMajorityTM.output
  clock := UnframedMajorityTM.clock
  runs := UnframedMajorityTM.unframed_majority_clock

private noncomputable def beforeAmplified {coins slots : Nat} (sim : TimedSimulator coins slots) (k : Nat) :
    SATQueryCertificate.Generator :=
  compose (collectResults ((2 * k) * coins) (beforeParts sim k)) SATFrameMergeTM.mergeGenerator

private noncomputable def afterAmplified {coins slots : Nat} (sim : TimedSimulator coins slots) (k : Nat) :
    SATQueryCertificate.Generator :=
  compose (collectResults ((2 * k) * coins + (2 * k) * slots) (afterParts sim k)) majorityGenerator

private theorem beforeAmplified_ok {coins slots : Nat} (sim : TimedSimulator coins slots) (k : Nat)
    (word : List Bool) (tape : Transcript ((2 * k) * coins)) :
    (beforeAmplified sim k).generate (beforeInput word tape) =
      frameWords (List.ofFn ((amplifiedRaw sim k).query word tape)) := by
  let front := unary word.length ++ word
  let bits := front ++ List.ofFn tape
  let queries : Fin (2 * k) → Fin slots → List Bool := fun i => sim.simulator.query word (splitTapes tape i)
  have actual : (collectResults ((2 * k) * coins) (beforeParts sim k)).generate bits =
      (beforeParts sim k).flatMap (fun g => g.generate bits) := by
    simpa only [List.length_ofFn, bits, front] using collect_results_values word (List.ofFn tape) (beforeParts sim k)
  have pieces : (beforeParts sim k).flatMap (fun g => g.generate bits) =
      SATFrameMergeTM.input (List.ofFn fun i => List.ofFn (queries i)) := by
    simp only [beforeParts, SATFrameMergeTM.input, List.flatMap_def, List.map_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    change sim.before.generate (selectSuffix (blockMask coins i) bits) = _
    rw [show selectSuffix (blockMask coins i) bits = beforeInput word (splitTapes tape i) from
      select_packed_block tape i front, sim.generate]
    rfl
  change SATFrameMergeTM.merged ((collectResults ((2 * k) * coins) (beforeParts sim k)).generate bits) = _
  rw [actual, pieces, SATFrameMergeTM.merged_frames]
  exact congrArg frameWords (ofFn_pairs queries).symm

private theorem afterAmplified_ok {coins slots : Nat} (sim : TimedSimulator coins slots) (k : Nat)
    (word : List Bool) (tape : Transcript ((2 * k) * coins)) (answers : Transcript ((2 * k) * slots)) :
    (afterAmplified sim k).generate (afterInput word tape answers) = [(amplifiedRaw sim k).output word tape answers] := by
  let front := unary word.length ++ word
  let bits := front ++ (List.ofFn tape ++ List.ofFn answers)
  let decisions : Fin (2 * k) → Bool := fun i => sim.simulator.output word (splitTapes tape i) (readTable answers i)
  have actual : (collectResults ((2 * k) * coins + (2 * k) * slots) (afterParts sim k)).generate bits =
      (afterParts sim k).flatMap (fun g => g.generate bits) := by
    simpa only [List.length_append, List.length_ofFn, bits, front] using
      collect_results_values word (List.ofFn tape ++ List.ofFn answers) (afterParts sim k)
  have pieces : (afterParts sim k).flatMap (fun g => g.generate bits) = List.ofFn decisions := by
    have oneCopy : ∀ i : Fin (2 * k), (selectGenerator (blockMask slots i ++ blockMask coins i) sim.after).generate bits =
        [decisions i] := by
      intro i
      change sim.after.generate (selectSuffix (blockMask slots i ++ blockMask coins i) bits) = _
      have picked : selectSuffix (blockMask slots i ++ blockMask coins i) bits =
          afterInput word (splitTapes tape i) (readTable answers i) := by
        simpa only [afterInput, SATQueryCertificate.frame, List.append_assoc, bits, front,
          show splitTapes tape i = readTable tape i from rfl] using
          select_two_packed_blocks tape answers i front
      rw [picked, sim.finish]
    have packed : (List.ofFn fun i => [decisions i]) = (List.ofFn decisions).map (fun b => [b]) := by
      rw [List.map_ofFn]
      rfl
    have functions : ((fun g : SATQueryCertificate.Generator => g.generate bits) ∘ fun i : Fin (2 * k) =>
        selectGenerator (blockMask slots i ++ blockMask coins i) sim.after) = fun i => [decisions i] :=
      funext oneCopy
    rw [afterParts, List.flatMap_def, List.map_ofFn, functions, packed]
    induction List.ofFn decisions with
    | nil => rfl
    | cons bit rest ih => simp [ih]
  change UnframedMajorityTM.output ((collectResults ((2 * k) * coins + (2 * k) * slots) (afterParts sim k)).generate bits) = _
  rw [actual, pieces, UnframedMajorityTM.output_on_toda_majority]
  congr 1
  change TodaExistential.majority decisions = decide (k < BatchAdvice.countBits decisions)
  simp only [TodaExistential.majority, BatchAdvice.countBits, List.sum_ofFn]

/-- Compile a fixed number of independent copies. Each child runs with
its own portion of the fair tape. All raw SAT queries are concatenated
into one frame, and a timed deterministic machine returns the majority. -/
noncomputable def amplified {coins slots : Nat} (sim : TimedSimulator coins slots) (k : Nat) :
    TimedSimulator ((2 * k) * coins) ((2 * k) * slots) where
  simulator := amplifiedRaw sim k
  before := beforeAmplified sim k
  after := afterAmplified sim k
  queryLength := sim.queryLength
  queriesBounded word tape i := by
    let j := (finProdFinEquiv.symm i).1
    let h := (finProdFinEquiv.symm i).2
    exact sim.queriesBounded word (splitTapes tape j) h
  generate := beforeAmplified_ok sim k
  finish := afterAmplified_ok sim k

theorem amplified_error {coins slots : Nat} (sim : TimedSimulator coins slots) (word : List Bool) (truth : Bool)
    (oracle : List Bool → Bool) (budget : Nat) (positive : 0 < budget)
    (error : 3 * eventCount (Transcript coins) (fun tape =>
      sim.simulator.output word tape (fun i => oracle (sim.simulator.query word tape i)) ≠ truth) ≤
        Fintype.card (Transcript coins)) :
    let k := amplificationCopies budget
    eventCount (Transcript ((2 * k) * coins)) (fun tape =>
      (amplified sim k).simulator.output word tape
        (fun i => oracle ((amplified sim k).simulator.query word tape i)) ≠ truth) ≤
      Fintype.card (Transcript ((2 * k) * coins)) / budget := by
  let k := amplificationCopies budget
  let e := splitTapes (copies := 2 * k) (coins := coins)
  let wrong := fun tapes : Fin (2 * k) → Transcript coins =>
    (sim.simulator.repeat k).output word tapes (fun i => oracle ((sim.simulator.repeat k).query word tapes i)) ≠ truth
  change eventCount _ (fun tape => wrong (e tape)) ≤ Fintype.card _ / budget
  have equal : eventCount _ (fun tape => wrong (e tape)) = eventCount _ wrong := by
    rw [eventCount_card, eventCount_card, Nat.card_congr (e.subtypeEquivOfSubtype (p := wrong))]
  rw [equal, Fintype.card_congr e]
  exact repeat_output_budget sim.simulator word truth budget positive oracle error

theorem exists_amplified_simulator {coins slots : Nat} (sim : TimedSimulator coins slots) (k : Nat) :
    ∃ repeated : TimedSimulator ((2 * k) * coins) ((2 * k) * slots),
      repeated.simulator = amplifiedRaw sim k ∧ repeated.queryLength = sim.queryLength :=
  ⟨amplified sim k, rfl, rfl⟩

/-- Choose a finite amplifier with one explicitly compiled SAT batch.
Its bad fair tapes occupy at most the requested fraction. -/
theorem exists_amplified_error {coins slots : Nat} (sim : TimedSimulator coins slots)
    (truth : List Bool → Bool) (oracle : List Bool → Bool) (budget : Nat) (positive : 0 < budget)
    (error : ∀ word, 3 * eventCount (Transcript coins) (fun tape =>
      sim.simulator.output word tape (fun i => oracle (sim.simulator.query word tape i)) ≠ truth word) ≤
        Fintype.card (Transcript coins)) :
    let k := amplificationCopies budget
    ∃ repeated : TimedSimulator ((2 * k) * coins) ((2 * k) * slots),
      repeated.simulator = amplifiedRaw sim k ∧ repeated.queryLength = sim.queryLength ∧
      ∀ word, eventCount (Transcript ((2 * k) * coins)) (fun tape =>
        repeated.simulator.output word tape (fun i => oracle (repeated.simulator.query word tape i)) ≠ truth word) ≤
      Fintype.card (Transcript ((2 * k) * coins)) / budget :=
  ⟨amplified sim (amplificationCopies budget), rfl, rfl,
    fun word => amplified_error sim word (truth word) oracle budget positive (error word)⟩

end NPOracle.RawSATBatch
