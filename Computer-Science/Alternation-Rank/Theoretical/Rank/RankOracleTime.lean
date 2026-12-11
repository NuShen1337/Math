import Theoretical.Machines.BitOracle.BitOracleTimeModel
import Theoretical.Rank.RankComplexity
import Theoretical.Rank.GlobalRankSearchTM

namespace NPOracle.BitOracleTime

open Turing StateTransition Polynomial ThresholdEncoding

noncomputable section

abbrev actualMachine : Machine where
  base := RankSearchTM.machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  queryStack := .search .query
  queryAlphabet := Equiv.refl Bool
  calls := fun | .search .ask => true | _ => false
  resume := fun _ bit => .push (.search (.source .selected)) (fun _ => bit)
    (.load (fun _ => .bit none) (.goto fun _ => .search .drain))

abbrev globalMachine : Machine where
  base := GlobalRankSearchTM.machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  queryStack := .search (.search .query)
  queryAlphabet := Equiv.refl Bool
  calls := fun | .search (.search .ask) => true | _ => false
  resume := fun _ bit => .push (.search (.search (.source .selected))) (fun _ => bit)
    (.load (fun _ => .search (.bit none)) (.goto fun _ => .search (.search .drain)))

private theorem map_refl (w : List Bool) : w.map (Equiv.refl Bool) = w := List.map_id w

private theorem actual_step (answer : List Bool → Bool) : actualMachine.step answer = RankSearchTM.step answer := by
  funext c
  obtain ⟨label, state, tapes⟩ := c
  cases label with
  | none => rfl
  | some l =>
    cases l <;> try rfl
    case search l =>
      cases l <;> try rfl
      simp [Machine.step, actualMachine, RankSearchTM.step, TM2.stepAux]
      let key : RankSearchTM.Stack := .search (.source .selected)
      exact congrArg (fun bits => some (TM2.Cfg.mk (some (RankSearchTM.Label.search .drain))
        (RankSearchTM.Register.bit none) (Function.update tapes key (answer bits :: tapes key))))
        (map_refl (tapes (.search .query)))

private theorem global_step (answer : List Bool → Bool) : globalMachine.step answer = GlobalRankSearchTM.step answer := by
  funext c
  obtain ⟨label, state, tapes⟩ := c
  cases label with
  | none => rfl
  | some l =>
    cases l <;> try rfl
    case search l =>
      cases l <;> try rfl
      case search l =>
        cases l <;> try rfl
        simp [Machine.step, globalMachine, GlobalRankSearchTM.step, TM2.stepAux]
        let key : GlobalRankSearchTM.Stack := .search (.search (.source .selected))
        exact congrArg (fun bits => some (TM2.Cfg.mk (some (GlobalRankSearchTM.Label.search (.search .drain)))
          (GlobalRankSearchTM.Register.search (.bit none)) (Function.update tapes key (answer bits :: tapes key))))
          (map_refl (tapes (.search (.search .query))))

private theorem stop_label (M : Machine) (answer : List Bool → Bool) (c : M.base.Cfg)
    (stop : M.step answer c = none) : c.l = none := by
  obtain ⟨l, state, tape⟩ := c
  cases l with
  | none => rfl
  | some l =>
    change (if M.calls l then some _ else some _) = none at stop
    split at stop <;> cases stop

private theorem canonical_bits (digits : List Bool) (width value : Nat)
    (size : digits.length = width) (reads : readNat digits = value) :
    digits = List.ofFn (binaryTranscript width value) := by
  let v : Transcript width := fun i => digits[i.val]'(by rw [size]; exact i.isLt)
  have word : List.ofFn v = digits := by
    apply List.ext_getElem
    · simp [size]
    · intro n hn hn'
      simp [v]
  have correct : binaryValue v = value := by rw [← readNat_ofFn, word, reads]
  rw [← correct, encode_binaryValue, word]

def actualClock : Polynomial Nat :=
  C 80 * (X + 1) ^ 3 + C 4 * (X + 1) + C 2 + C 12 * (X + 1) * (C 2 * X + C 2)

def globalClock : Polynomial Nat :=
  C 32 * (X + 1) ^ 2 + actualClock.comp (C 5 * X) + C 2

theorem actual_exact_polytime : FPWithNEXP₂ actualRankBits := by
  refine ⟨ActualRankEncoding.Language, RankNondeterministic.actual_in_nexp, actualMachine, actualClock, fun raw => ?_⟩
  let answer := characteristic ActualRankEncoding.Language
  obtain ⟨c, run, halt, width, value⟩ := ActualRankEncoding.exactValueMachine raw
  have stop : actualMachine.step answer c = none := by rw [actual_step]; exact halt
  refine ⟨c, ?_, stop_label actualMachine answer c stop, ?_⟩
  · change Nonempty (EvalsToInTime (actualMachine.step answer) (initList RankSearchTM.machine (raw.map id))
      (some c) (actualClock.eval raw.length))
    rw [actual_step]
    have move := congrArg (fun bits : List Bool => Nonempty (EvalsToInTime (RankSearchTM.step answer)
      (initList RankSearchTM.machine bits) (some c) (actualClock.eval raw.length))) (List.map_id raw)
    apply move.mpr
    have eq : actualClock.eval raw.length = RankSearchTM.timeBound raw.length := by simp [actualClock, RankSearchTM.timeBound]
    rw [eq]
    exact run
  · change (c.stk (.search .output)).map id = actualRankBits raw
    rw [List.map_id]
    exact canonical_bits _ _ _ width value

theorem global_exact_polytime : FPWithNEXP₂ globalRankBits := by
  refine ⟨ActualRankEncoding.Language, RankNondeterministic.actual_in_nexp, globalMachine, globalClock, fun raw => ?_⟩
  let answer := characteristic ActualRankEncoding.Language
  obtain ⟨c, run, halt, width, value⟩ := GlobalRankSearchTM.exactValueMachine raw
  have stop : globalMachine.step answer c = none := by rw [global_step]; exact halt
  refine ⟨c, ?_, stop_label globalMachine answer c stop, ?_⟩
  · change Nonempty (EvalsToInTime (globalMachine.step answer) (initList GlobalRankSearchTM.machine (raw.map id))
      (some c) (globalClock.eval raw.length))
    rw [global_step]
    have move := congrArg (fun bits : List Bool => Nonempty (EvalsToInTime (GlobalRankSearchTM.step answer)
      (initList GlobalRankSearchTM.machine bits) (some c) (globalClock.eval raw.length))) (List.map_id raw)
    apply move.mpr
    have eq : globalClock.eval raw.length = GlobalRankSearchTM.timeBound raw.length := by
      simp [globalClock, GlobalRankSearchTM.timeBound, GlobalRankExpandTM.timeBound, actualClock, RankSearchTM.timeBound]
    rw [eq]
    exact run
  · change (c.stk (.search (.search .output))).map id = globalRankBits raw
    rw [List.map_id]
    refine canonical_bits _ _ _ width ?_
    cases decoded : GlobalRankEncoding.readInstance raw with
    | none =>
      simpa only [decoded, GlobalRankEncoding.exactValueProgram, OracleDecision.eval] using value
    | some I =>
      have wanted := (GlobalRankEncoding.exactValueProgram_spec decoded).1
      rw [decoded] at value
      exact Nat.le_antisymm (wanted.2 _ value.1) (value.2 _ wanted.1)

theorem actual_rank_value (raw : List Bool) :
    readNat (actualRankBits raw) = (ActualRankEncoding.exactValueProgram raw).eval (characteristic ActualRankEncoding.Language) := by
  obtain ⟨c, _, _, width, value⟩ := ActualRankEncoding.exactValueMachine raw
  have bits : c.stk (.search .output) = actualRankBits raw := canonical_bits _ _ _ width value
  rw [← bits]
  exact value

/-- For every language in NEXP₂, one call to the exact actual-rank
function suffices after a polynomial-time transformation. Both yes
and no inputs are mapped to well-formed signed instances. -/
theorem actual_rank_one_value_call (language : List Bool → Prop) (inClass : NondeterministicTime.NEXP₂ language) :
    ∃ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) ∧
      ∀ raw, ∃ I, ActualRankEncoding.readInstance (f raw) = some I ∧
        (language raw ↔ I.threshold ≤ readNat (actualRankBits (f raw))) := by
  obtain ⟨f, timed, reduction⟩ := NondeterministicTime.actual_rank_last_bit_hard language inClass
  refine ⟨f, timed, fun raw => ?_⟩
  obtain ⟨⟨base, read⟩, correct⟩ := reduction raw
  have respects : Respects (ActualRankEncoding.ofLastBit base).signs.graph (ActualRankEncoding.ofLastBit base).system := by
    rw [ActualRankEncoding.ofLastBit_system]
    change Respects (FinalOutput.extendSigns base.signs).graph (FinalOutput.actual (base.formula.eval ·))
    rw [FinalOutput.extendSigns_graph]
    exact FinalOutput.actual_respects
  refine ⟨ActualRankEncoding.ofLastBit base, read, correct.trans ?_⟩
  rw [actual_rank_value]
  exact ActualRankEncoding.language_iff_exactValue read respects

end

end NPOracle.BitOracleTime
