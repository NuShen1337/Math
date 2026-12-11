import Theoretical.Witness.RawLayerThresholdMark
import Theoretical.Machines.Core.RawClassicalLayerBisection

namespace NPOracle.OracleDiagonal.RawLayerThresholdTM

open Turing ThresholdEncoding NondeterministicTime
open ClockedTM2Budget.Machine (UniformRun append_run)
open LayerThresholdInputTM (Prepared prepare)

private theorem follow {O : Oracle} {a b c : Cfg} {m n : Nat}
    (first : UniformRun (step O) a m b) (second : UniformRun (step O) b n c) : UniformRun (step O) a (m + n) c := by
  induction first with
  | refl _ => simpa only [Nat.zero_add] using second
  | @step a middle last ticks advance seg ih =>
    rw [Nat.add_right_comm ticks 1 n]
    exact .step advance (ih second)

private theorem prepare_reply (O : Oracle) (word : Word) :
    RawClassicalLayerBisection.answer O word =
      match prepare word with
      | .answer yes => yes
      | .query q cut => layerThreshold q cut O := by
  cases parse : readUnary word with
  | none => simp only [RawClassicalLayerBisection.answer, prepare, parse]
  | some info =>
    obtain ⟨q, bits⟩ := info
    simp only [RawClassicalLayerBisection.answer, prepare, parse, ClassicalLayerBisection.answer,
      ClockedLayerThreshold.query_answer]
    by_cases zero : readNat bits = 0
    · simp [layerThreshold, zero]
    · by_cases fits : readNat bits < 2 ^ q
      · simp only [zero, fits, ite_false, ite_true]
      · simp [layerThreshold, zero, fits]

private theorem fitted {raw : Word} {q cut : Nat} (status : prepare raw = .query q cut) :
    0 < cut ∧ cut < 2 ^ q ∧ q ≤ raw.length := by
  cases parse : readUnary raw with
  | none => cases (show Prepared.answer false = .query q cut from by simpa only [prepare, parse] using status)
  | some input =>
    obtain ⟨layer, bits⟩ := input
    by_cases zero : readNat bits = 0
    · cases (show Prepared.answer true = .query q cut from by simpa only [prepare, parse, zero, ite_true] using status)
    by_cases fits : readNat bits < 2 ^ layer
    · have same : Prepared.query layer (readNat bits) = .query q cut := by
        simpa only [prepare, parse, zero, fits, ite_false, ite_true] using status
      cases same
      have n := readUnary_length parse
      exact ⟨Nat.zero_lt_of_ne_zero zero, fits, by omega⟩
    · cases (show Prepared.answer false = .query q cut from by simpa only [prepare, parse, zero, fits, ite_false] using status)

private theorem mark_cost (q cut : Nat) :
    ClockedLayerMarkTM.clock (ClockedLayerThreshold.markAddress q cut []) (4 * q) = 10 * q + 4 := by
  simp only [ClockedLayerMarkTM.clock, ClockedLayerThreshold.markAddress, List.length_append,
    List.length_replicate, List.length_cons, List.length_ofFn, List.length_nil, Nat.add_zero]
  omega

/-- The tagged raw oracle query is decided by a finite nondeterministic
stack machine with at most one direct base-oracle call per branch.
The same clock works on invalid input, zero, and positive thresholds. -/
theorem raw_accepts (O : Oracle) (raw : Word) :
    (∃ c time, Run (step O) (initList machine raw) time c ∧ time ≤ 16 * (raw.length + 1) ∧ accepts c) ↔
      RawClassicalLayerBisection.answer O raw = true := by
  obtain ⟨used, preClock, result, prep, ready⟩ := LayerThresholdInputTM.run_prepare raw
  have first := embed_input O prep
  rw [initial] at first
  rw [prepare_reply O raw]
  cases parsed : prepare raw with
  | answer yes =>
    simp only [parsed] at ready
    obtain ⟨stops, reply⟩ := ready
    let last := earlyFinish result yes
    have setupRun := follow first (UniformRun.step (fun b => input_reply O b result yes stops reply) (UniformRun.refl last))
    constructor
    · rintro ⟨c, _, ran, _, stop, accepted⟩
      obtain ⟨_, _, tail⟩ := setupRun.drop_prefix ran (fun b => frozen O b c stop)
      have same := (frozen_run tail rfl).1
      rw [same] at accepted
      exact Option.some.inj (Sum.inr.inj accepted)
    · intro answer
      exact ⟨last, used + 1, setupRun.to_run false, by omega, rfl, congrArg (fun b => (Sum.inr (some b) : Register)) answer⟩
  | query q cut =>
    simp only [parsed] at ready
    have ⟨positive, inRange, qLen⟩ := fitted parsed
    have exactReady : result = LayerThresholdInputTM.ready q cut := ready
    rw [exactReady] at first
    let p := ClockedLayerThreshold.markAddress q cut []
    let atMark := ClockedLayerMarkTM.start p (4 * q)
    have setupRun : UniformRun (step O) (initList machine raw) (used + 2) (markImage atMark) :=
      follow first (.step (fun b => ready_step O b q cut) (.step (fun b => handoff O b q cut) (.refl _)))
    have spec := ClockedLayerMarkTM.prepared_threshold O q cut positive inRange
    constructor
    · rintro ⟨c, _, ran, _, stop, accepted⟩
      obtain ⟨_, _, tail⟩ := setupRun.drop_prefix ran (fun b => frozen O b c stop)
      obtain ⟨real, _, work, halts, eq, _⟩ := project_mark tail stop
      rw [eq] at accepted
      have yes : real.var = some true := Sum.inr.inj accepted
      obtain ⟨mark, length, answer⟩ := ClockedLayerMarkTM.acceptance_sound O p (4 * q) work halts yes
      have markExec := (ClockedLayerMarkTM.acceptance_exact O p (4 * q)).mpr ⟨mark, length, answer⟩
      rw [mark_cost q cut] at markExec
      exact spec.mp markExec
    · intro yes
      obtain ⟨real, ticks, ran, cost, halt, reply⟩ := spec.mpr yes
      have all := append_run (setupRun.to_run false)
        (append_run (mark_run ran) (.step false (finish_step O false halt) (.refl _)))
      exact ⟨finishImage real, used + 2 + (ticks + 1), all, by omega, rfl, congrArg Sum.inr reply⟩

end NPOracle.OracleDiagonal.RawLayerThresholdTM
