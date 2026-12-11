import Theoretical.Machines.SAT.SATWitnessVerificationTMModel
import Theoretical.Machines.SAT.SATWitnessPreparationTM
import Theoretical.Machines.Circuits.RawCircuitTM

namespace NPOracle.SATWitnessVerificationTM

open Turing StateTransition ThresholdEncoding SATQueryCertificate

noncomputable section

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (a b : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step a (some b) n)

private theorem one {a b : Cfg} (h : step a = some b) : RunsIn a b 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩
private theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (g : RunsIn b c n) :
    RunsIn a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step m n a b (some c) h g⟩
private theorem widen {a b : Cfg} {m n : Nat} (h : RunsIn a b m) (le : m ≤ n) :
    RunsIn a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

private theorem prep_injective : Function.Injective prepare.slot := by intro x y h; cases h; rfl

private def reverseSlot : Stack → Option RawCircuitTM.Stack
  | .prepare .output => some (.compiler .source)
  | .evaluate k => some k
  | _ => none

private theorem evaluate_injective : Function.Injective evaluate.slot := by
  intro x y h
  have recover (k : RawCircuitTM.Stack) : reverseSlot (evaluate.slot k) = some k := by
    cases k with | compiler j => cases j <;> rfl | _ => rfl
  exact Option.some.inj ((recover x).symm.trans ((congrArg reverseSlot h).trans (recover y)))

private theorem witness_roundtrip (q : Query) (word : List Bool) (size : word.length = q.width) :
    List.ofFn (assignment q word) = word := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using size.symm
  · intro i hi hj
    simp only [List.getElem_ofFn,assignment,List.getElem?_eq_getElem hj,Option.getD_some]

private theorem prepared_input (q : Query) (w : List Bool) (size : w.length = q.width) :
    SATWitnessPreparationTM.assembled q.width w (encodeFormula q.formula) = verificationInput q w := by
  unfold SATWitnessPreparationTM.assembled verificationInput RawCircuitTM.input
  rw [witness_roundtrip q w size,GridTiling.formula_circuit_code]
  simp only [List.append_assoc]

private def work (input : List Bool) : Tapes :=
  StackPhaseLink.place prepare empty (SATWitnessPreparationTM.final input).stk

private theorem enter_evaluation (input : List Bool) :
    step (StackPhaseLink.image prepare empty (SATWitnessPreparationTM.final input)) =
      some (StackPhaseLink.image evaluate (work input) (initList RawCircuitTM.machine input)) := by
  have tape := StackPhaseLink.place_agrees evaluate evaluate_injective (work input) (work input)
    (initList RawCircuitTM.machine input).stk (fun k => by
      cases k with
      | compiler j =>
        cases j with
        | source => exact StackPhaseLink.place_here prepare prep_injective _ _ .output
        | _ => exact StackPhaseLink.place_other prepare _ _ _ (by rintro ⟨t,e⟩; cases e)
      | _ => exact StackPhaseLink.place_other prepare _ _ _ (by rintro ⟨t,e⟩; cases e))
    (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [tape]
  rfl

private theorem output_clock (n f t : Nat) (h : n+1+f = t) :
    6*n+2*f+9+1+(32*(3*n+4+f+1)^2+1) ≤ checkClock t+6*t+5 := by
  have input : 3*n+4+f+1 ≤ 3*t+5 := by omega
  have evaluate := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left input 2)
  unfold checkClock
  omega

/-- The same finite machine receives the original query and assignment on
two tapes, constructs the evaluator input, and returns its exact answer. -/
theorem run_witness_value {word : List Bool} {q : Query} (decoded : read word = some q)
    (w : List Bool) (size : w.length = q.width) :
    ∃ c : Cfg, Nonempty (EvalsToInTime machine.step (start word w) (some c) (timeBound word.length)) ∧
      c.l = none ∧ c.stk (.evaluate .results) = [q.formula.eval (assignment q w)] := by
  let input := verificationInput q w
  have prep := SATWitnessPreparationTM.run_preparation q.width (encodeFormula q.formula) w size
  rw [prepared_input q w size] at prep
  have front := StackPhaseLink.embed_run prepare prep_injective (fun _ => rfl) empty
    SATWitnessPreparationTM.instructions instructions (fun _ => rfl) prep
  have raw : word = unary q.width ++ encodeFormula q.formula := read_exact decoded
  have begin : start word w = StackPhaseLink.image prepare empty
      (SATWitnessPreparationTM.start (unary q.width ++ encodeFormula q.formula) w) := by rw [raw]; rfl
  rw [← begin] at front
  let result := haltList RawCircuitTM.machine [q.formula.eval (assignment q w)]
  have evaluation : Nonempty (EvalsToInTime RawCircuitTM.machine.step (initList RawCircuitTM.machine input)
      (some result) (32*(input.length+1)^2)) := by
    have h := RawCircuitTM.raw_circuit_quadratic (BooleanCircuit.ofFormula q.formula) (assignment q w)
    rw [BooleanCircuit.eval_ofFormula] at h
    exact h
  have evaluateRun := StackPhaseLink.embed_run evaluate evaluate_injective (fun _ => rfl) (work input)
    RawCircuitTM.instructions instructions (fun _ => rfl) evaluation
  let c : Cfg := ⟨none,.inl {},StackPhaseLink.place evaluate (work input) result.stk⟩
  have close : step (StackPhaseLink.image evaluate (work input) result) = some c := by
    have source : StackPhaseLink.place evaluate (work input) result.stk (.prepare .output) = [] :=
      StackPhaseLink.place_here evaluate evaluate_injective _ _ (.compiler .source)
    unfold StackPhaseLink.image
    change some (TM2.stepAux (instructions .finish) (.inr result.var)
      (StackPhaseLink.place evaluate (work input) result.stk)) = some c
    simp [instructions,TM2.stepAux,prepare,source,c]
  have h := follow (follow front (one (enter_evaluation input))) (follow evaluateRun (one close))
  have inputLength : input.length = 3*q.width+4+(encodeFormula q.formula).length := by
    unfold input verificationInput RawCircuitTM.input
    rw [GridTiling.formula_circuit_code]
    simp only [List.length_append,unary_length,List.length_ofFn]
    omega
  have wordLength : q.width+1+(encodeFormula q.formula).length = word.length := by
    rw [raw,List.length_append,unary_length]
  have bound := output_clock q.width (encodeFormula q.formula).length word.length wordLength
  rw [inputLength] at h
  refine ⟨c,widen h bound,rfl,?_⟩
  exact StackPhaseLink.place_here evaluate evaluate_injective _ _ .results

private theorem run_preparation_rejection (word witness : List Bool) (clock : Nat)
    (s : SATWitnessPreparationTM.Cfg) (stop : s.l = none) (reject : s.var.valid = false)
    (prep : Nonempty (EvalsToInTime SATWitnessPreparationTM.machine.step
      (SATWitnessPreparationTM.start word witness) (some s) clock)) :
    ∃ c : Cfg, Nonempty (EvalsToInTime machine.step (start word witness) (some c) (clock+1)) ∧
      c.l = none ∧ c.stk (.evaluate .results) = [] := by
  have run := StackPhaseLink.embed_run prepare prep_injective (fun _ => rfl) empty
    SATWitnessPreparationTM.instructions instructions (fun _ => rfl) prep
  let c : Cfg := ⟨none,.inl s.var,StackPhaseLink.place prepare empty s.stk⟩
  have close : step (StackPhaseLink.image prepare empty s) = some c := by
    unfold StackPhaseLink.image
    rw [stop]
    change some (TM2.stepAux (instructions .handoff) (.inl s.var) (StackPhaseLink.place prepare empty s.stk)) = some c
    simp [instructions,TM2.stepAux,prepare,c]
    exact reject
  have blank : c.stk (.evaluate .results) = [] :=
    StackPhaseLink.place_other prepare _ _ _ (by rintro ⟨k,e⟩; cases e)
  have all := follow run (one close)
  exact ⟨c,all,rfl,blank⟩

/-- A length mismatch is rejected before the circuit evaluator is entered. -/
theorem run_width_rejection (n : Nat) (formula witness : List Bool) (size : witness.length ≠ n) :
    ∃ c : Cfg, Nonempty (EvalsToInTime machine.step (start (unary n ++ formula) witness) (some c) (2*n+3)) ∧
      c.l = none ∧ c.stk (.evaluate .results) = [] := by
  obtain ⟨s,prep,stop,reject⟩ := SATWitnessPreparationTM.run_wrong_width n formula witness size
  exact run_preparation_rejection _ _ _ s stop reject prep

theorem run_unary_rejection (word witness : List Bool) (bad : readUnary word = none) :
    ∃ c : Cfg, Nonempty (EvalsToInTime machine.step (start word witness) (some c) (word.length+2)) ∧
      c.l = none ∧ c.stk (.evaluate .results) = [] := by
  obtain ⟨s,prep,stop,reject⟩ := SATWitnessPreparationTM.run_missing_width word witness bad
  exact run_preparation_rejection _ _ _ s stop reject prep

/-- An assignment is a YES certificate exactly when the joined machine
halts accepting from its original query and witness tapes. -/
theorem sat_iff_witness_run (word : List Bool) :
    CircuitSATGeneratorTM.SAT word ↔
      ∃ q w c, read word = some q ∧ w.length = q.width ∧
        Nonempty (EvalsToInTime machine.step (start word w) (some c) (timeBound word.length)) ∧
        c.l = none ∧ c.stk (.evaluate .results) = [true] := by
  rw [sat_iff_read]
  constructor
  · rintro ⟨q,parsed,x,yes⟩
    let w := List.ofFn x
    have witness : assignment q w = x := by
      funext i
      simp [w,assignment,i.isLt]
    obtain ⟨c,run,halt,result⟩ := run_witness_value parsed w List.length_ofFn
    exact ⟨q,w,c,parsed,List.length_ofFn,run,halt,result.trans (by rw [witness,yes])⟩
  · rintro ⟨q,w,c,parsed,size,⟨path⟩,halt,result⟩
    obtain ⟨d,⟨verified⟩,stop,value⟩ := run_witness_value parsed w size
    have stopped (s : Cfg) (h : s.l = none) : machine.step s = none := by
      obtain ⟨l,r,t⟩ := s
      cases l with | none => rfl | some l => cases h
    have accepted : c ∈ StateTransition.eval machine.step (start word w) :=
      mem_eval.mpr ⟨reaches_of_evalsTo _ path.toEvalsTo,stopped c halt⟩
    have computed : d ∈ StateTransition.eval machine.step (start word w) :=
      mem_eval.mpr ⟨reaches_of_evalsTo _ verified.toEvalsTo,stopped d stop⟩
    have same : c = d := Part.mem_unique accepted computed
    rw [same,value] at result
    exact ⟨q,parsed,assignment q w,(List.cons.inj result).1⟩

end

end NPOracle.SATWitnessVerificationTM
