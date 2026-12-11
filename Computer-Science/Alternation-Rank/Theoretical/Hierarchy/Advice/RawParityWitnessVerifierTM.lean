import Theoretical.Hierarchy.Advice.RawParityWitnessVerifierTMModel
import Theoretical.Hierarchy.Advice.RawParityWitnessInputTM

namespace NPOracle.RawParityWitnessVerifierTM

open Turing StateTransition StackPhaseLink
open BinaryResidue LocalArithmetization.CoordinateCircuit ThresholdEncoding

set_option backward.isDefEq.respectTransparency false

private abbrev RunsIn (a b : Cfg) (n : Nat) := Nonempty (EvalsToInTime machine.step a (some b) n)

private abbrev Finishes (a : Cfg) (bit : Bool) (n : Nat) :=
  ∃ b : Cfg, b.l = none ∧ b.stk (.evaluate .results) = [bit] ∧ RunsIn a b n

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {a b c : Cfg} {p q : Nat} (h : RunsIn a b p) (k : RunsIn b c q) : RunsIn a c (p + q) := by
  obtain ⟨st⟩ := h
  obtain ⟨en⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step p q _ _ _ st en⟩

private theorem thenFinish {a b : Cfg} {p q : Nat} {bit : Bool} (h : RunsIn a b p) (k : Finishes b bit q) :
    Finishes a bit (p + q) := by
  obtain ⟨finish, hl, hb, tail⟩ := k
  exact ⟨finish, hl, hb, thenRun h tail⟩

private theorem finishMono {a : Cfg} {bit : Bool} {p q : Nat} (h : Finishes a bit p) (hpq : p ≤ q) : Finishes a bit q := by
  obtain ⟨finish, hl, hb, ⟨tail⟩⟩ := h
  exact ⟨finish, hl, hb, ⟨⟨tail.toEvalsTo, tail.steps_le_m.trans hpq⟩⟩⟩

private def prepareLayout (c : RawParityWitnessInputTM.Cfg) : ∀ k, List (Alphabet k)
  | .prepare k => c.stk k
  | .evaluate _ => []

private def prepareImage (c : RawParityWitnessInputTM.Cfg) : Cfg :=
  ⟨some (c.l.elim .prepared .prepare), {prepare := c.var}, prepareLayout c⟩

private theorem prepared_image (c : RawParityWitnessInputTM.Cfg) : image preparePhase emptyStacks c = prepareImage c := by
  unfold image prepareImage
  rw [place_agrees preparePhase (fun _ _ he => Stack.prepare.inj he) emptyStacks (prepareLayout c) c.stk]
  · rfl
  · intro k
    rfl
  · intro k h
    cases k with
    | prepare k => exact (h ⟨k, rfl⟩).elim
    | evaluate _ => rfl

private theorem evaluate_slot_injective : Function.Injective evaluatePhase.slot := by
  intro x y h
  cases x with
  | compiler x => cases x <;> cases y with | compiler y => cases y <;> (cases h; try rfl) | _ => cases h
  | wires | results | displaced => cases y with | compiler y => cases y <;> cases h | _ => cases h <;> rfl

private def evaluateLayout (padding : List Bool) (c : RawCircuitTM.Cfg) : ∀ k, List (Alphabet k)
  | .prepare .word => c.stk (.compiler .source)
  | .prepare .witness => padding
  | .prepare _ => []
  | .evaluate (.compiler .source) => []
  | .evaluate k => c.stk k

private def evaluateImage (padding : List Bool) (c : RawCircuitTM.Cfg) : Cfg :=
  ⟨some (c.l.elim .checked .evaluate), {evaluate := c.var}, evaluateLayout padding c⟩

private theorem evaluated_image (padding : List Bool) (c : RawCircuitTM.Cfg) :
    image evaluatePhase (evaluateLayout padding (RawCircuitTM.result [] false)) c = evaluateImage padding c := by
  unfold image evaluateImage
  rw [place_agrees evaluatePhase evaluate_slot_injective _ (evaluateLayout padding c) c.stk]
  · rfl
  · intro k
    cases k with | compiler k => cases k <;> rfl | _ => rfl
  · intro k h
    cases k with
    | prepare k => cases k with | word => exact (h ⟨.compiler .source, rfl⟩).elim | _ => rfl
    | evaluate k =>
      cases k with
      | compiler k =>
        by_cases hs : k = .source
        · subst k
          rfl
        · have hk : evaluatePhase.slot (.compiler k) = .evaluate (.compiler k) := by
            cases k <;> simp_all [evaluatePhase, evaluateSlot]
          exact (h ⟨_, hk⟩).elim
      | wires => exact (h ⟨.wires, rfl⟩).elim
      | results => exact (h ⟨.results, rfl⟩).elim
      | displaced => exact (h ⟨.displaced, rfl⟩).elim

private theorem embed_preparation {a b : RawParityWitnessInputTM.Cfg} {n : Nat}
    (h : Nonempty (EvalsToInTime RawParityWitnessInputTM.machine.step a (some b) n)) :
    RunsIn (prepareImage a) (prepareImage b) n := by
  have run := embed_run preparePhase (fun _ _ he => Stack.prepare.inj he) (fun _ => rfl) emptyStacks
    RawParityWitnessInputTM.instructions instructions (fun _ => rfl) h
  rw [prepared_image, prepared_image] at run
  exact run

private theorem embed_evaluation (padding : List Bool) {a b : RawCircuitTM.Cfg} {n : Nat}
    (h : Nonempty (EvalsToInTime RawCircuitTM.machine.step a (some b) n)) :
    RunsIn (evaluateImage padding a) (evaluateImage padding b) n := by
  have run := embed_run evaluatePhase evaluate_slot_injective (fun _ => rfl)
    (evaluateLayout padding (RawCircuitTM.result [] false)) RawCircuitTM.instructions instructions (fun _ => rfl) h
  rw [evaluated_image, evaluated_image] at run
  exact run

private theorem start_image (word witness : List Bool) :
    prepareImage (RawParityWitnessInputTM.start word witness) = start word witness := by
  unfold prepareImage start
  congr
  funext k
  cases k with | prepare k => cases k <;> rfl | evaluate k => rfl

private theorem handoff (word padding : List Bool) :
    machine.step (prepareImage (RawParityWitnessInputTM.final word padding)) =
      some (evaluateImage padding (initList RawCircuitTM.machine word)) := by
  change (some (⟨some (.evaluate RawCircuitTM.machine.main), {},
    prepareLayout (RawParityWitnessInputTM.final word padding)⟩ : Cfg)) = _
  unfold evaluateImage
  congr
  funext k
  cases k with
  | prepare k => cases k <;> rfl
  | evaluate k => cases k with | compiler k => cases k <;> rfl | _ => rfl

private theorem blocked_preparation {c : RawParityWitnessInputTM.Cfg} (hl : c.l = none) (hv : c.var.valid = false) :
    Finishes (prepareImage c) false 1 := by
  unfold prepareImage
  rw [hl]
  let finish : Cfg := TM2.stepAux (.push (.evaluate .results) (fun _ => false) .halt)
    ({prepare := c.var} : Register) (prepareLayout c)
  refine ⟨finish, rfl, ?_, one ?_⟩
  · simp [finish, TM2.stepAux, prepareLayout]
  · simp [machine, FinTM2.step, TM2.step, instructions, TM2.stepAux, hv, finish]

private def pendingPadding (tail : List Bool) (value answer : Bool) : Cfg :=
  ⟨some .padding, {answer}, evaluateLayout tail (RawCircuitTM.result [] value)⟩

private theorem after_eval (tail : List Bool) (value : Bool) :
    machine.step (evaluateImage tail (RawCircuitTM.result [] value)) = some (pendingPadding tail value value) := by
  change TM2.step instructions _ = _
  simp [evaluateImage, evaluateLayout, pendingPadding, RawCircuitTM.result, TM2.step, instructions, TM2.stepAux,
    readResult, List.head?, Option.isSome, Option.getD]

private theorem padding_bit (tail : List Bool) (b value answer : Bool) :
    machine.step (pendingPadding (b :: tail) value answer) = some (pendingPadding tail value (answer && !b)) := by
  change TM2.step instructions _ = _
  simp [pendingPadding, evaluateLayout, TM2.step, instructions, TM2.stepAux, List.head?, List.tail,
    Option.isSome, Option.getD]
  funext k
  cases k with | prepare k => cases k <;> rfl | evaluate k => cases k with | compiler k => cases k <;> rfl | _ => rfl

private theorem padding_halt (value answer : Bool) : Finishes (pendingPadding [] value answer) answer 1 := by
  let finish := TM2.stepAux emitResult ({answer} : Register) (evaluateLayout [] (RawCircuitTM.result [] value))
  refine ⟨finish, rfl, ?_, one ?_⟩
  · simp [finish, emitResult, TM2.stepAux, evaluateLayout, RawCircuitTM.result]
  · change TM2.step instructions _ = _
    simp [pendingPadding, evaluateLayout, TM2.step, instructions, TM2.stepAux, List.head?, List.tail,
      Option.isSome, finish, emitResult, RawCircuitTM.result]
    congr
    funext k
    cases k with | prepare k => cases k <;> rfl | evaluate k => rfl

private theorem scan_padding (tail : List Bool) (value answer : Bool) :
    Finishes (pendingPadding tail value answer) (answer && tail.all (! ·)) (tail.length + 1) := by
  induction tail generalizing answer with
  | nil => simpa using padding_halt value answer
  | cons b tail ih =>
    simpa only [List.length_cons, List.all_cons, Bool.and_assoc, Nat.add_assoc, Nat.add_comm 1] using
      thenFinish (one (padding_bit tail b value answer)) (ih (answer && !b))

private theorem reject_eval (padding : List Bool) (c : RawCircuitTM.Cfg) (hl : c.l = none)
    (hbad : c.stk .results = [] ∨ (c.stk (.compiler .source) ≠ [] ∧ (c.stk .results).tail = [])) :
    Finishes (evaluateImage padding c) false 1 := by
  let s := evaluateLayout padding c
  have hsrc : s (.prepare .word) = c.stk (.compiler .source) := rfl
  have hout : s (.evaluate .results) = c.stk .results := rfl
  let r : Register := {evaluate := c.var}
  have hbase : evaluateImage padding c = ⟨some .checked, r, s⟩ := by
    simp [evaluateImage, hl, s, r]
  cases hs : c.stk (.compiler .source) with
  | nil =>
    have he : c.stk .results = [] := hbad.resolve_right (by simp [hs])
    let finish : Cfg := TM2.stepAux (.push (.evaluate .results) (fun _ => false) .halt) {r with bit := none} s
    refine ⟨finish, rfl, ?_, one ?_⟩
    · simp [finish, TM2.stepAux, hout, he]
    · rw [hbase]
      change TM2.step instructions _ = _
      simp [TM2.step, instructions, TM2.stepAux, readResult, hsrc, hout, hs, he, List.head?, Option.isSome, finish]
  | cons b rest =>
    have ht : (c.stk .results).tail = [] := hbad.elim (fun he => by simp [he]) And.right
    let finish := TM2.stepAux emitResult ({} : Register) s
    refine ⟨finish, rfl, ?_, one ?_⟩
    · simp [finish, emitResult, TM2.stepAux, hout, ht]
    · rw [hbase]
      change TM2.step instructions _ = _
      simp [TM2.step, instructions, TM2.stepAux, hsrc, hs, List.head?, Option.isSome, finish]

private theorem splitWitness {n width : Nat} (h : n ≤ width) (w : Fin width → Bool) :
    List.ofFn w = List.ofFn (fun i : Fin n => w (i.castLE h)) ++ RawParityWitnessTM.witnessTail h w := by
  rw [RawParityWitnessTM.witnessTail, ← List.ofFn_fin_append, List.ofFn_congr (Nat.add_sub_of_le h).symm w]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact congrArg w (Fin.ext rfl)
  · rw [Fin.append_right]

theorem whole_parity_code_of_parse {word body : List Bool} {n : Nat} {C : BooleanCircuit n}
    (hu : readUnary word = some (n, body)) (hc : ActualRankEncoding.readCircuit n body = some (C, [])) :
    readParityCircuit word = some ⟨n, C⟩ := by
  have hword := readUnary_prefix hu
  rw [ActualRankEncoding.readCircuit_prefix hc, List.append_nil] at hword
  rw [hword]
  exact read_parity_circuit_encode ⟨n, C⟩

private theorem valid_parse_requires_end {word body : List Bool} {n : Nat} {q : CircuitQuery}
    (hu : readUnary word = some (n, body)) (hq : readParityCircuit word = some q) :
    ∃ C : BooleanCircuit n, ActualRankEncoding.readCircuit n body = some (C, []) := by
  have hw := encode_parity_circuit_of_read hq
  have hu' : readUnary word = some (q.1, ActualRankEncoding.encodeCircuit q.2) := by
    rw [← hw, encodeParityCircuit, readUnary_encode]
  rw [hu, Option.some.injEq, Prod.mk.injEq] at hu'
  obtain ⟨hn, hb⟩ := hu'
  subst n
  rw [hb]
  exact ⟨q.2, by simpa using ActualRankEncoding.readCircuit_encode q.2 []⟩

private theorem zero_tail_test {n width : Nat} (h : n ≤ width) (w : Fin width → Bool) :
    ((RawParityWitnessTM.witnessTail h w).all (! ·)) = decide (∀ i : Fin width, n ≤ i.val → w i = false) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hz i hi
    let own : Fin (width - n) := ⟨i.val - n, by have hi' := i.isLt; omega⟩
    have hall : w i ∈ RawParityWitnessTM.witnessTail h w := by
      rw [RawParityWitnessTM.witnessTail, List.mem_ofFn]
      refine ⟨own, congrArg w (Fin.ext ?_)⟩
      change n + (i.val - n) = i.val
      omega
    simpa using hz _ hall
  · intro hz b hb
    rw [RawParityWitnessTM.witnessTail, List.mem_ofFn] at hb
    obtain ⟨i, rfl⟩ := hb
    have he := hz ((i.natAdd n).cast (Nat.add_sub_of_le h)) (by simp [Fin.val_natAdd])
    simp [he]

private theorem parse_clock_le {n bodyLength length : Nat} (hn : n ≤ length) (hb : bodyLength ≤ length) :
    3 * n + 3 + FormulaCompilerTM.circuitParseBudget n bodyLength + 1 ≤ 32 * (2 * length + 1) ^ 2 := by
  have hm : (2 * (n + bodyLength) + 10) * (bodyLength + 1) ≤ (4 * length + 10) * (length + 1) := by
    apply Nat.mul_le_mul <;> omega
  unfold FormulaCompilerTM.circuitParseBudget
  nlinarith

/-- From separate raw input and fixed-width witness stacks, the finite
machine returns the witness predicate within a quadratic clock. A missing
arity, a malformed body, or a circuit with trailing input bits is rejected. -/
theorem run_raw_parity_witness (word : List Bool) (witness : Fin word.length → Bool) :
    ∃ finish : Cfg, finish.l = none ∧ finish.stk (.evaluate .results) = [rawParityWitness word witness] ∧
      Nonempty (EvalsToInTime machine.step (start word (List.ofFn witness)) (some finish) (timeBound word.length)) := by
  cases hu : readUnary word with
  | none =>
    obtain ⟨bad, hl, hv, fail⟩ := RawParityWitnessInputTM.reject_missing_word_arity word (List.ofFn witness) hu
    have hf : readParityCircuit word = none := by simp [readParityCircuit, hu]
    have run := embed_preparation fail
    rw [start_image] at run
    have result := thenFinish run (blocked_preparation hl hv)
    rw [rawParityWitness, hf]
    exact finishMono result (by unfold timeBound; omega)
  | some parsed =>
    obtain ⟨n, body⟩ := parsed
    have hword := readUnary_prefix hu
    have hlen : word.length = n + 1 + body.length := by rw [hword, List.length_append, unary_length]
    have hn : n ≤ word.length := by omega
    let x : Transcript n := fun i => witness (i.castLE hn)
    let tail := RawParityWitnessTM.witnessTail hn witness
    have hprep := embed_preparation (RawParityWitnessInputTM.prepare_word_assignment n body (List.ofFn x) tail
      List.length_ofFn)
    have hs : unary n ++ body = word := hword.symm
    rw [start_image, hs, ← splitWitness hn witness] at hprep
    have load := thenRun hprep (one (handoff (RawCircuitTM.input x body) tail))
    have hin : (RawCircuitTM.input x body).length ≤ 2 * word.length := by
      simp only [RawCircuitTM.input, List.length_append, List.length_ofFn, unary_length]
      omega
    have ht : tail.length ≤ word.length := by simp [tail, RawParityWitnessTM.witnessTail]
    have ht' : 4 * n + 2 * body.length + 5 ≤ 4 * word.length + 1 := by omega
    cases hc : ActualRankEncoding.readCircuit n body with
    | none =>
      obtain ⟨bad, hl, hout, reject⟩ := RawCircuitTM.reject_malformed_body hc x
      have complete := thenRun load (embed_evaluation tail reject)
      have result := thenFinish complete (reject_eval tail bad hl (Or.inl hout))
      have hf : readParityCircuit word = none := by
        cases he : readParityCircuit word with
        | none => rfl
        | some q =>
          obtain ⟨_, hvalid⟩ := valid_parse_requires_end hu he
          rw [hc] at hvalid
          cases hvalid
      rw [rawParityWitness, hf]
      have htime := parse_clock_le hn (by omega : body.length ≤ word.length)
      exact finishMono result (by unfold timeBound; omega)
    | some parsed =>
      obtain ⟨C, suffix⟩ := parsed
      have base := embed_evaluation tail (RawCircuitTM.decode_and_evaluate_quadratic hc x).1
      have complete := thenRun load base
      have hclock : 32 * ((RawCircuitTM.input x body).length + 1) ^ 2 ≤ 32 * (2 * word.length + 1) ^ 2 := by
        gcongr
      cases suffix with
      | nil =>
        have hq := whole_parity_code_of_parse hu hc
        have scanning := thenRun complete (one (after_eval tail (C.eval x)))
        have result := thenFinish scanning (scan_padding tail (C.eval x) (C.eval x))
        have hanswer : rawParityWitness word witness = (C.eval x && tail.all (! ·)) := by
          simp only [rawParityWitness, hq, dite_eq_left hn, circuitWitnessAtWidth, tail, zero_tail_test, x]
        rw [hanswer]
        exact finishMono result (by unfold timeBound; omega)
      | cons bit rest =>
        have reject := reject_eval tail (RawCircuitTM.result (bit :: rest) (C.eval x)) rfl
          (Or.inr ⟨List.cons_ne_nil _ _, rfl⟩)
        have result := thenFinish complete reject
        have hf : readParityCircuit word = none := by
          cases he : readParityCircuit word with
          | none => rfl
          | some q =>
            obtain ⟨_, hvalid⟩ := valid_parse_requires_end hu he
            rw [hc, Option.some.injEq, Prod.mk.injEq] at hvalid
            exact False.elim (List.cons_ne_nil _ _ hvalid.2)
        rw [rawParityWitness, hf]
        exact finishMono result (by unfold timeBound; omega)

end NPOracle.RawParityWitnessVerifierTM
