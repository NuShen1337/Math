import Theoretical.Machines.SAT.SATQueryCertificateModel
import Theoretical.Machines.Core.StackRunSize
import Theoretical.Machines.Circuits.CircuitSATGeneratorTM
import Theoretical.Rank.EncodingConsumption

namespace NPOracle.SATQueryCertificate

open Turing StateTransition ThresholdEncoding

private theorem read_components {raw : List Bool} {q : Query} (h : read raw = some q) :
    ∃ body, readUnary raw = some (q.width,body) ∧ readFormula q.width body.length body = some (q.formula,[]) := by
  unfold read at h
  cases u : readUnary raw with
  | none => simp [u] at h
  | some parts =>
    obtain ⟨n,body⟩ := parts
    cases f : readFormula n body.length body with
    | none => simp [u,f] at h
    | some parts =>
      obtain ⟨p,tail⟩ := parts
      cases tail with
      | nil =>
        simp [u,f] at h
        subst q
        exact ⟨body,rfl,f⟩
      | cons b tail => simp [u,f] at h

theorem read_exact {raw : List Bool} {q : Query} (h : read raw = some q) : raw = encode q := by
  obtain ⟨body,u,f⟩ := read_components h
  rw [readUnary_prefix u, readFormula_prefix f]
  simp [encode]

theorem read_encode (q : Query) : read (encode q) = some q := by
  have formula := readFormula_encode q.formula (encodeFormula q.formula).length (formula_lengths q.formula).1 []
  rw [List.append_nil] at formula
  cases q
  simp [read,encode,readUnary_encode,formula]

theorem sat_iff_read (word : List Bool) :
    CircuitSATGeneratorTM.SAT word ↔ ∃ q, read word = some q ∧ ∃ x : Transcript q.width, q.formula.eval x = true := by
  constructor
  · rintro ⟨n,body,u,p,f,x,yes⟩
    exact ⟨⟨n,p⟩,by simp [read,u,f],x,yes⟩
  · rintro ⟨q,h,x,yes⟩
    obtain ⟨body,u,f⟩ := read_components h
    exact ⟨q.width,body,u,q.formula,f,x,yes⟩

private theorem assignment_encode (q : Query) (x : Transcript q.width) :
    assignment q (List.ofFn x) = x := by
  funext i
  simp [assignment,i.isLt]

private theorem verify_input_length (q : Query) (w : List Bool) :
    (verificationInput q w).length + 1 ≤ 3*(encode q).length+5 := by
  rw [verificationInput, RawCircuitTM.input, GridTiling.formula_circuit_code]
  simp only [encode,List.length_append,unary_length,List.length_ofFn]
  omega

private theorem halt_answer_injective (a b : Bool) :
    haltList RawCircuitTM.machine [a] = haltList RawCircuitTM.machine [b] → a = b := by
  intro equal
  have out := congrArg (fun c => c.stk RawCircuitTM.Stack.results) equal
  change [a] = [b] at out
  exact List.cons.inj out |>.1

private theorem verify_answer (word : List Bool) (q : Query) (parsed : read word = some q) (w : List Bool) :
    Nonempty (TM2OutputsInTime RawCircuitTM.machine (verificationInput q w)
      (some [q.formula.eval (assignment q w)]) (checkClock word.length)) := by
  obtain ⟨run⟩ := RawCircuitTM.raw_circuit_quadratic (BooleanCircuit.ofFormula q.formula) (assignment q w)
  have inputLe : (verificationInput q w).length+1 ≤ 3*word.length+5 := by
    rw [read_exact parsed]
    exact verify_input_length q w
  have bound := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left inputLe 2)
  have out : (BooleanCircuit.ofFormula q.formula).eval (assignment q w) =
      q.formula.eval (assignment q w) := BooleanCircuit.eval_ofFormula _ _
  rw [out] at run
  exact ⟨⟨run.toEvalsTo,run.steps_le_m.trans bound⟩⟩

private theorem verification_unique (q : Query) (w : List Bool) {a b : Bool} {c₁ c₂ : Nat}
    (first : TM2OutputsInTime RawCircuitTM.machine (verificationInput q w) (some [a]) c₁)
    (second : TM2OutputsInTime RawCircuitTM.machine (verificationInput q w) (some [b]) c₂) : a = b := by
  have reached : haltList RawCircuitTM.machine [a] ∈
      StateTransition.eval RawCircuitTM.machine.step (initList RawCircuitTM.machine (verificationInput q w)) :=
    mem_eval.mpr ⟨reaches_of_evalsTo _ first.toEvalsTo,rfl⟩
  have reachedAgain : haltList RawCircuitTM.machine [b] ∈
      StateTransition.eval RawCircuitTM.machine.step (initList RawCircuitTM.machine (verificationInput q w)) :=
    mem_eval.mpr ⟨reaches_of_evalsTo _ second.toEvalsTo,rfl⟩
  exact halt_answer_injective a b (Part.mem_unique reached reachedAgain)

/-- Exactly the SAT queries with a satisfying assignment have a correctly
sized YES witness and an accepting trajectory of the raw verification
machine. The known decoded format is required in both directions. -/
theorem sat_iff_verification_run (word : List Bool) :
    CircuitSATGeneratorTM.SAT word ↔
      ∃ q w, read word = some q ∧ w.length = q.width ∧ w.length ≤ word.length ∧
        Nonempty (TM2OutputsInTime RawCircuitTM.machine (verificationInput q w)
          (some [true]) (checkClock word.length)) := by
  rw [sat_iff_read]
  constructor
  · rintro ⟨q,parsed,x,yes⟩
    let w := List.ofFn x
    have size : w.length = q.width := List.length_ofFn
    have maxSize : w.length ≤ word.length := by
      obtain ⟨body,width,_⟩ := read_components parsed
      rw [size,readUnary_length width]
      omega
    have run := verify_answer word q parsed w
    rw [assignment_encode q x, yes] at run
    exact ⟨q,w,parsed,size,maxSize,run⟩
  · rintro ⟨q,w,parsed,_,_,⟨yes⟩⟩
    obtain ⟨expected⟩ := verify_answer word q parsed w
    exact ⟨q,parsed,assignment q w,verification_unique q w expected yes⟩

/-- A negative query either fails to decode or every width-correct
assignment has a rejecting verification trajectory. -/
theorem unsat_iff_verification_runs (word : List Bool) :
    ¬CircuitSATGeneratorTM.SAT word ↔ read word = none ∨
      ∃ q, read word = some q ∧ ∀ w : List Bool, w.length = q.width →
        Nonempty (TM2OutputsInTime RawCircuitTM.machine (verificationInput q w) (some [false])
          (checkClock word.length)) := by
  rw [sat_iff_read]
  cases h : read word with
  | none => simp
  | some q =>
    constructor
    · intro rejected
      right
      refine ⟨q,rfl,fun w _ => ?_⟩
      have answer : q.formula.eval (assignment q w) = false := by
        cases value : q.formula.eval (assignment q w) with
        | false => rfl
        | true => exact False.elim (rejected ⟨q,rfl,assignment q w,value⟩)
      simpa only [answer] using verify_answer word q h w
    · rintro (bad | ⟨p,valid,all⟩)
      · cases bad
      · cases valid
        rintro ⟨r,valid,x,answer⟩
        cases valid
        let w := List.ofFn x
        obtain ⟨no⟩ := all w List.length_ofFn
        have yes := verify_answer word q h w
        rw [assignment_encode q x,answer] at yes
        obtain ⟨yes⟩ := yes
        cases verification_unique q w no yes

private theorem init_tape_length (M : FinTM2) (word : List (M.Γ M.k₀)) (k : M.K) :
    ((initList M word).stk k).length ≤ word.length := by
  by_cases equal : k = M.k₀
  · subst k
    simp [initList]
  · simp [initList,equal]

private theorem final_tape_length (M : FinTM2) (word : List (M.Γ M.k₁)) :
    ((haltList M word).stk M.k₁).length = word.length := by simp [haltList]

private theorem cast_length {A B : Type} (eq : A = B) (word : List A) :
    (cast (congrArg List eq) word).length = word.length := by subst B; rfl

/-- A generated query's raw bit count is bounded by its machine clock and
the length of the framed input, even when the generated word is malformed. -/
theorem generated_query_length (G : Generator) (program history : List Bool) :
    (G.query program history).length ≤ G.queryClock.eval (frame program history).length := by
  let input := frame program history
  let fromAlphabet := cast (congrArg List G.inputBool.symm) input
  let toAlphabet := cast (congrArg List G.outputBool.symm) (G.generate input)
  have run : Nonempty (EvalsToInTime G.machine.step (initList G.machine fromAlphabet)
      (some (haltList G.machine toAlphabet)) (G.clock.eval input.length)) := G.runs input
  have h := StackRunSize.length_after_run G.machine run G.machine.k₁
  rw [final_tape_length] at h
  have bound := h.trans (Nat.add_le_add_right (init_tape_length G.machine fromAlphabet G.machine.k₁) _)
  change toAlphabet.length ≤ fromAlphabet.length+G.clock.eval input.length*StackRunSize.machineBound G.machine at bound
  unfold toAlphabet fromAlphabet at bound
  rw [cast_length G.outputBool.symm (G.generate input),cast_length G.inputBool.symm input,
    Nat.mul_comm (G.clock.eval input.length)] at bound
  simpa only [Generator.queryClock,Generator.query,input,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,
    Polynomial.eval_C] using bound

/-- For arbitrary encoded generator fields and histories, the YES witness
verifier uses quadratic time in a polynomial bound on the generated word. -/
theorem generated_yes (G : Generator) (program history : List Bool) :
    CircuitSATGeneratorTM.SAT (G.query program history) ↔
      ∃ q w, read (G.query program history) = some q ∧ w.length = q.width ∧
        w.length ≤ G.queryClock.eval (frame program history).length ∧
        Nonempty (TM2OutputsInTime RawCircuitTM.machine (verificationInput q w) (some [true])
          (checkClock (G.queryClock.eval (frame program history).length))) := by
  let word := G.query program history
  let limit := G.queryClock.eval (frame program history).length
  have size : word.length ≤ limit := generated_query_length G program history
  have clock : checkClock word.length ≤ checkClock limit := by
    unfold checkClock
    gcongr
  constructor
  · intro accepted
    obtain ⟨q,w,parsed,correct,small,⟨run⟩⟩ := (sat_iff_verification_run word).mp accepted
    exact ⟨q,w,parsed,correct,small.trans size,⟨⟨run.toEvalsTo,run.steps_le_m.trans clock⟩⟩⟩
  · rintro ⟨q,w,parsed,correct,_,⟨run⟩⟩
    obtain ⟨expected⟩ := verify_answer word q parsed w
    exact (sat_iff_read word).mpr ⟨q,parsed,assignment q w,verification_unique q w expected run⟩

end NPOracle.SATQueryCertificate
