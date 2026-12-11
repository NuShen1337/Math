import Theoretical.Machines.Core.RawClassicalLayerBisectionModel
import Theoretical.Witness.ClassicalLayerBisection
import Theoretical.Machines.Core.ThresholdEncoding
import Theoretical.Machines.Core.TimedMachine

namespace NPOracle.OracleDiagonal.RawClassicalLayerBisection

open Turing StateTransition

private abbrev RunsIn (O : Oracle) (a b : Cfg) (time : Nat) :=
  Nonempty (EvalsToInTime (step O) a (some b) time)

private def embed (c : RankBisectionTM.Cfg) : Cfg := ⟨c.l.map Label.search, c.var, c.stk⟩

private theorem lift_aux (code : RankBisectionTM.Code) (value : Option Bool)
    (cells : RankBisectionTM.Stack → List Bool) :
    TM2.stepAux (lift code) value cells = embed (TM2.stepAux code value cells) := by
  induction code generalizing value cells <;> simp_all [lift, TM2.stepAux, embed, Function.comp_def]
  case branch f _ _ ih₁ ih₂ => cases f value <;> simp_all

private theorem embed_step (O : Oracle) (c : RankBisectionTM.Cfg) :
    step O (embed c) = (RankBisectionTM.step (answer O) c).map embed := by
  rcases c with ⟨l, value, cells⟩
  cases l with
  | none => rfl
  | some l =>
      cases l <;> simp [step, embed, RankBisectionTM.step, machine, RankBisectionTM.machine,
        FinTM2.step, TM2.step, instructions] <;> exact lift_aux _ _ _

private theorem one {O : Oracle} {a b : Cfg} (move : step O a = some b) : RunsIn O a b 1 :=
  ⟨⟨⟨1, move⟩, le_rfl⟩⟩

private theorem then_run {O : Oracle} {a b c : Cfg} {first second : Nat}
    (scan : RunsIn O a b first) (search : RunsIn O b c second) : RunsIn O a c (first + second) := by
  obtain ⟨scan⟩ := scan
  obtain ⟨search⟩ := search
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (step O) first second a b (some c) scan search⟩

private def scanTapes (word : Word) (seen : Nat) : RankBisectionTM.Stack → List Bool
  | .query => word
  | .source .pending => List.replicate seen false
  | .source .header => List.replicate seen true
  | _ => []

private def scanning (word : Word) (seen : Nat) : Cfg :=
  ⟨some .scan, none, scanTapes word seen⟩

private theorem init_scan (word : Word) : initList machine word = scanning word 0 := by
  unfold initList machine scanning
  congr 1
  funext k
  cases k with | source f => cases f <;> rfl | _ => rfl

private theorem more (O : Oracle) (word : Word) (seen : Nat) :
    step O (scanning (true :: word) seen) = some (scanning word (seen + 1)) := by
  unfold scanning
  simp only [step, machine, FinTM2.step, TM2.step, instructions, TM2.stepAux, jump,
    scanTapes, List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some,
    Bool.cond_true, Option.some.injEq]
  congr 1
  funext k
  cases k with
  | source f => cases f <;> simp [scanTapes, Function.update, List.replicate_succ]
  | _ => simp [scanTapes, Function.update]

private theorem scanned (O : Oracle) (seen : Nat) :
    step O (scanning [] seen) =
      some (embed (RankBisectionTM.start (ThresholdEncoding.unary seen) seen)) := by
  unfold scanning
  simp only [step, machine, FinTM2.step, TM2.step, instructions, TM2.stepAux, jump,
    scanTapes, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, Option.some.injEq]
  unfold embed RankBisectionTM.start RankBisectionTM.ready RankBisectionTM.config RankBisectionTM.inputTapes
  congr 1
  funext k
  cases k with
  | source f => cases f <;> simp [scanTapes, Function.update, ThresholdEncoding.unary]
  | _ => simp [scanTapes, Function.update]

private theorem scan_run (O : Oracle) (n seen : Nat) :
    RunsIn O (scanning (List.replicate n true) seen)
      (embed (RankBisectionTM.start (ThresholdEncoding.unary (seen + n)) (seen + n))) (n + 1) := by
  induction n generalizing seen with
  | zero => simpa only [List.replicate_zero, Nat.add_zero] using one (scanned O seen)
  | succ n ih =>
      simpa [List.replicate_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        then_run (one (more O (List.replicate n true) seen)) (ih (seen + 1))

private theorem scan_reject (O : Oracle) (word : Word) (seen : Nat) (bad : word.all id = false) :
    ∃ c, RunsIn O (scanning word seen) c (word.length + 1) ∧ step O c = none ∧ c.stk .output = [] := by
  induction word generalizing seen with
  | nil => simp at bad
  | cons b rest ih =>
    cases b with
    | true =>
        obtain ⟨c, exec, halt, out⟩ := ih (seen + 1) (by simpa using bad)
        exact ⟨c, by simpa [Nat.add_comm (1 : Nat)] using then_run (one (more O rest seen)) exec, halt, out⟩
    | false =>
        let c : Cfg := ⟨none, none, scanTapes rest seen⟩
        have h : step O (scanning (false :: rest) seen) = some c := by
          unfold scanning c
          simp only [step, machine, FinTM2.step, TM2.step, instructions, TM2.stepAux, scanTapes, List.head?_cons,
            List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false, Option.some.injEq]
          congr 1
          funext k
          cases k with | source f => cases f <;> simp [scanTapes, Function.update] | _ =>
            simp [scanTapes, Function.update]
        exact ⟨c, ⟨⟨⟨1, h⟩, by simp⟩⟩, rfl, rfl⟩

private theorem valid_word (word : Word) (valid : word.all id = true) :
    word = List.replicate word.length true := by
  induction word with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false => simp at valid
    | true =>
        have tail : rest = List.replicate rest.length true := ih (by simpa using valid)
        exact congrArg (List.cons true) tail

theorem answer_tagged (O : Oracle) (q : Nat) (bits : Word) :
    answer O (ThresholdEncoding.unary q ++ bits) =
      (ClockedLayerThreshold.query q (ThresholdEncoding.readNat bits)).answer O := by
  simp [answer, ClassicalLayerBisection.answer, ThresholdEncoding.readUnary_encode]

theorem language_unary (O : Oracle) (q : Nat) :
    language O (List.replicate q true) = orderedLayerLabel q O := by
  have all : (List.replicate q true).all id = true := by
    induction q with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  simp only [language, all, ite_true, List.length_replicate]

/-- A raw unary word supplies both the layer and the search width. Every
oracle query is framed with this layer and interpreted by the same oracle
reply function, regardless of the original input. -/
theorem run (O : Oracle) (word : Word) :
    ∃ c, Nonempty (EvalsToInTime (step O) (initList machine word) (some c) (clock word.length)) ∧
      step O c = none ∧ ((ThresholdEncoding.readNat (c.stk .output) % 2) == 1) = language O word := by
  by_cases valid : word.all id = true
  · let q := word.length
    let header := ThresholdEncoding.unary q
    have first := scan_run O q 0
    simp only [Nat.zero_add] at first
    rw [← valid_word word valid, ← init_scan] at first
    let bits := RankBisectionTM.searchBits (answer O) header [] q
    obtain ⟨exec, halted, out⟩ := RankBisectionTM.run_bisection (answer O) header q
    have rest := map_timed_run (image := embed) (g := step O) (fun a b h => by rw [embed_step, h]; rfl) exec
    have value := RankBisectionTM.searchBits_eval (answer O) (fun cut => layerThreshold q cut O) header q
      (fun suffix => by simp [header, answer_tagged, ClockedLayerThreshold.query_answer])
    refine ⟨embed (RankBisectionTM.final header bits), then_run first rest, ?_, ?_⟩
    · rw [embed_step, halted]
      rfl
    · change (ThresholdEncoding.readNat ((RankBisectionTM.final header bits).stk .output) % 2 == 1) = language O word
      rw [out, value]
      simp only [language, valid, ite_true, orderedLayerLabel, q]
  · have bad : word.all id = false := Bool.eq_false_of_not_eq_true valid
    obtain ⟨c, ⟨exec⟩, halt, output⟩ := scan_reject O word 0 bad
    have timeOK : word.length + 1 ≤ clock word.length := Nat.le_add_right _ _
    rw [← init_scan] at exec
    refine ⟨c, ⟨⟨exec.toEvalsTo, exec.steps_le_m.trans timeOK⟩⟩, halt, ?_⟩
    rw [output]
    simp [language, bad, ThresholdEncoding.readNat, binaryValue]

end NPOracle.OracleDiagonal.RawClassicalLayerBisection
