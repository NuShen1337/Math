import Theoretical.Machines.SAT.SATWitnessWire
import Theoretical.Machines.SAT.SATWitnessPreparationTM
import Theoretical.Rank.EncodingConsumption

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
private theorem eval_injective : Function.Injective evaluate.slot := by
  intro x y h
  have recover (k : RawCircuitTM.Stack) : reverseSlot (evaluate.slot k) = some k := by
    cases k with | compiler j => cases j <;> rfl | _ => rfl
  exact Option.some.inj ((recover x).symm.trans ((congrArg reverseSlot h).trans (recover y)))

private def wrapped (n : Nat) (body : List Bool) := unary 1 ++ unary n ++ body
private def retained (bits : List Bool) : Tapes := StackPhaseLink.place prepare empty (SATWitnessPreparationTM.final bits).stk

private theorem enter (bits : List Bool) :
    step (StackPhaseLink.image prepare empty (SATWitnessPreparationTM.final bits)) =
      some (StackPhaseLink.image evaluate (retained bits) (initList RawCircuitTM.machine bits)) := by
  have tape := StackPhaseLink.place_agrees evaluate eval_injective (retained bits) (retained bits)
    (initList RawCircuitTM.machine bits).stk (fun k => by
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

private theorem finish_invalid (bits : List Bool) (c : RawCircuitTM.Cfg) (halt : c.l = none)
    (result : c.stk .results = [] ∨ ∃ b : Bool, c.stk .results = [b] ∧ c.stk (.compiler .source) ≠ []) :
    ∃ done : Cfg, step (StackPhaseLink.image evaluate (retained bits) c) = some done ∧
      done.l = none ∧ done.stk (.evaluate .results) = [] := by
  let tapes := StackPhaseLink.place evaluate (retained bits) c.stk
  let after := TM2.stepAux (instructions .finish) (.inr c.var) tapes
  have move : step (StackPhaseLink.image evaluate (retained bits) c) = some after := by
    unfold StackPhaseLink.image
    rw [halt]
    rfl
  have actualSource : tapes (.prepare .output) = c.stk (.compiler .source) :=
    StackPhaseLink.place_here evaluate eval_injective _ _ (.compiler .source)
  have actualResult : tapes (.evaluate .results) = c.stk .results :=
    StackPhaseLink.place_here evaluate eval_injective _ _ .results
  refine ⟨after,move,?_⟩
  rcases result with emptyOut | ⟨b,single,nonempty⟩
  · cases h : c.stk (.compiler .source) <;>
      simp [after,instructions,TM2.stepAux,prepare,actualSource,actualResult,h,emptyOut,List.head?,Option.isSome] <;> rfl
  · cases h : c.stk (.compiler .source) with
    | nil => exact False.elim (nonempty h)
    | cons head tail =>
      simp [after,instructions,TM2.stepAux,prepare,actualSource,actualResult,h,single,List.head?,Option.isSome]

private theorem run_body_reject (n : Nat) (body : List Bool) (x : Transcript n) (c : RawCircuitTM.Cfg)
    (halt : c.l = none)
    (result : c.stk .results = [] ∨ ∃ b : Bool, c.stk .results = [b] ∧ c.stk (.compiler .source) ≠ [])
    (clock : Nat) (checks : Nonempty (EvalsToInTime RawCircuitTM.machine.step
      (initList RawCircuitTM.machine (RawCircuitTM.input x (wrapped n body))) (some c) clock)) :
    ∃ done : Cfg, RunsIn (start (unary n ++ body) (List.ofFn x)) done
      (SATWitnessPreparationTM.preparationClock n body.length+1+(clock+1)) ∧
      done.l = none ∧ done.stk (.evaluate .results) = [] := by
  let bits := RawCircuitTM.input x (wrapped n body)
  have initial : SATWitnessPreparationTM.assembled n (List.ofFn x) body = bits := by
    simp only [bits,SATWitnessPreparationTM.assembled,RawCircuitTM.input,wrapped,List.append_assoc]
  have setup := SATWitnessPreparationTM.run_preparation n body (List.ofFn x) List.length_ofFn
  rw [initial] at setup
  have a := StackPhaseLink.embed_run prepare prep_injective (fun _ => rfl) empty
    SATWitnessPreparationTM.instructions instructions (fun _ => rfl) setup
  have b := StackPhaseLink.embed_run evaluate eval_injective (fun _ => rfl) (retained bits)
    RawCircuitTM.instructions instructions (fun _ => rfl) checks
  obtain ⟨done,last,stopped,rejected⟩ := finish_invalid bits c halt result
  exact ⟨done,follow (follow a (one (enter bits))) (follow b (one last)),stopped,rejected⟩

private theorem extra_clock (n f check : Nat) (h : check ≤ SATQueryCertificate.checkClock (n+1+f)) :
    SATWitnessPreparationTM.preparationClock n f + 1 + (check + 1) ≤ timeBound (n+1+f) := by
  unfold SATWitnessPreparationTM.preparationClock timeBound
  omega

private theorem body_parser_clock (n f : Nat) :
    3*n+3+FormulaCompilerTM.circuitParseBudget n (n+3+f)+1 ≤ SATQueryCertificate.checkClock (n+1+f) := by
  let M := 3*(n+1+f)+5
  have A : 2*(n+(n+3+f))+10 ≤ 2*M := by dsimp [M]; omega
  have B : n+3+f+1 ≤ M := by dsimp [M]; omega
  have prod := Nat.mul_le_mul A B
  have linear : 5*n+4 ≤ 5*M := by dsimp [M]; omega
  have Mpos : 0 < M := by dsimp [M]; omega
  have quad : M ≤ M^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right M Mpos
  have spread := Nat.mul_le_mul_left 5 quad
  change 3*n+3+FormulaCompilerTM.circuitParseBudget n (n+3+f)+1 ≤ 32*M^2
  unfold FormulaCompilerTM.circuitParseBudget
  rw [Nat.mul_assoc 2 M M, ← pow_two] at prod
  omega

private theorem decoded_body_size (n : Nat) (body : List Bool) :
    (wrapped n body).length = n+3+body.length := by simp only [wrapped,List.length_append,unary_length]; omega

theorem run_bad_formula (n : Nat) (body : List Bool) (x : Transcript n)
    (failed : readFormula n body.length body = none) :
    ∃ c : Cfg, Nonempty (EvalsToInTime machine.step (start (unary n ++ body) (List.ofFn x)) (some c)
      (timeBound (unary n ++ body).length)) ∧ c.l = none ∧ c.stk (.evaluate .results) = [] := by
  have readCircuit : ActualRankEncoding.readCircuit n (wrapped n body) = none := by
    unfold wrapped
    rw [read_formula_as_circuit, failed]
    rfl
  obtain ⟨c,halt,emptyResult,run⟩ := RawCircuitTM.reject_malformed_body readCircuit x
  obtain ⟨d,whole,stop,emptyOut⟩ := run_body_reject n body x c halt (Or.inl emptyResult) _ run
  have high := body_parser_clock n body.length
  refine ⟨d,widen whole ?_,stop,emptyOut⟩
  rw [List.length_append,unary_length]
  exact extra_clock _ _ _ (by simpa only [decoded_body_size] using high)

theorem run_trailing_formula (n : Nat) (body : List Bool) (x : Transcript n)
    (p : UnboundedFormula (Fin n)) (tail : List Bool)
    (parsed : readFormula n body.length body = some (p,tail)) (hasTail : tail ≠ []) :
    ∃ c : Cfg, Nonempty (EvalsToInTime machine.step (start (unary n ++ body) (List.ofFn x)) (some c)
      (timeBound (unary n ++ body).length)) ∧ c.l = none ∧ c.stk (.evaluate .results) = [] := by
  have readCircuit : ActualRankEncoding.readCircuit n (wrapped n body) = some (BooleanCircuit.ofFormula p,tail) := by
    unfold wrapped
    rw [read_formula_as_circuit,parsed]
    rfl
  obtain ⟨run, _⟩ := RawCircuitTM.decode_and_evaluate_quadratic readCircuit x
  let c := RawCircuitTM.result tail ((BooleanCircuit.ofFormula p).eval x)
  obtain ⟨d,whole,stop,out⟩ := run_body_reject n body x c rfl (Or.inr ⟨_,rfl,hasTail⟩) _ run
  have bound : (RawCircuitTM.input x (wrapped n body)).length+1 ≤ 3*(n+1+body.length)+5 := by
    simp only [RawCircuitTM.input,List.length_append,unary_length,List.length_ofFn,decoded_body_size]
    omega
  refine ⟨d,widen whole ?_,stop,out⟩
  rw [List.length_append,unary_length]
  exact extra_clock _ _ _ (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left bound 2))

private theorem width_clock (n f : Nat) : 2*n+3 ≤ timeBound (n+1+f) := by
  unfold timeBound
  omega

private theorem word_clock (n : Nat) : n+2 ≤ timeBound n := by
  unfold timeBound
  omega

/-- Invalid query syntax halts with an empty output, including a missing
width terminator, a malformed formula, and unconsumed trailing bits. -/
theorem run_invalid_query (word witness : List Bool) (bad : read word = none) :
    ∃ c : Cfg, Nonempty (EvalsToInTime machine.step (start word witness) (some c) (timeBound word.length)) ∧
      c.l = none ∧ c.stk (.evaluate .results) = [] := by
  cases width : readUnary word with
  | none =>
    obtain ⟨c,run,halt,result⟩ := run_unary_rejection word witness width
    exact ⟨c,widen run (word_clock word.length),halt,result⟩
  | some pair =>
    obtain ⟨n,body⟩ := pair
    have raw : word = unary n ++ body := readUnary_prefix width
    by_cases witnessWidth : witness.length = n
    · let x : Transcript n := fun i => witness[i.val]?.getD false
      have exactWitness : List.ofFn x = witness := by
        apply List.ext_getElem
        · simpa only [List.length_ofFn] using witnessWidth.symm
        · intro i _ hi
          simp only [List.getElem_ofFn,x,List.getElem?_eq_getElem hi,Option.getD_some]
      rw [raw,← exactWitness]
      cases decode : readFormula n body.length body with
      | none => exact run_bad_formula n body x decode
      | some pair =>
        obtain ⟨p,tail⟩ := pair
        have nonempty : tail ≠ [] := by
          intro emptyTail
          subst tail
          unfold SATQueryCertificate.read at bad
          simp [width,decode] at bad
        exact run_trailing_formula n body x p tail decode nonempty
    · obtain ⟨c,run,halt,result⟩ := run_width_rejection n body witness witnessWidth
      rw [raw,List.length_append,unary_length]
      exact ⟨c,widen run (width_clock n body.length),halt,result⟩

private theorem terminal (c : Cfg) (h : c.l = none) : machine.step c = none := by
  obtain ⟨l,r,t⟩ := c
  cases l with | none => rfl | some l => cases h

private theorem same_terminal {a c d : Cfg} {m n : Nat}
    (first : EvalsToInTime machine.step a (some c) m) (second : EvalsToInTime machine.step a (some d) n)
    (firstHalt : c.l = none) (secondHalt : d.l = none) : c = d :=
  Part.mem_unique
    (mem_eval.mpr ⟨reaches_of_evalsTo _ first.toEvalsTo,terminal c firstHalt⟩)
    (mem_eval.mpr ⟨reaches_of_evalsTo _ second.toEvalsTo,terminal d secondHalt⟩)

/-- The raw machine cannot certify an invalid query or a wrong-width
witness. The acceptance specification has no external parsing premise. -/
theorem sat_iff_actual_raw_witness (word : List Bool) :
    CircuitSATGeneratorTM.SAT word ↔
      ∃ w c, Nonempty (EvalsToInTime machine.step (start word w) (some c) (timeBound word.length)) ∧
        c.l = none ∧ c.stk (.evaluate .results) = [true] := by
  rw [sat_iff_witness_run]
  constructor
  · rintro ⟨q,w,c,_,_,run,halt,out⟩
    exact ⟨w,c,run,halt,out⟩
  · rintro ⟨w,c,⟨run⟩,halt,out⟩
    cases parsed : read word with
    | none =>
      obtain ⟨d,⟨bad⟩,stop,emptyOut⟩ := run_invalid_query word w parsed
      rw [same_terminal run bad halt stop,emptyOut] at out
      cases out
    | some q =>
      by_cases proper : w.length = q.width
      · exact ⟨q,w,c,rfl,proper,⟨run⟩,halt,out⟩
      · have raw : word = unary q.width ++ encodeFormula q.formula := read_exact parsed
        obtain ⟨d,⟨bad⟩,stop,emptyOut⟩ := run_width_rejection q.width (encodeFormula q.formula) w proper
        rw [← raw] at bad
        rw [same_terminal run bad halt stop,emptyOut] at out
        cases out

end

end NPOracle.SATWitnessVerificationTM
