import Theoretical.Hierarchy.H2.H2LownessReplay
import Theoretical.Hierarchy.Advice.RawParityWitnessVerifierTM
import Theoretical.Hierarchy.Toda.TodaRawWriter
import Theoretical.Hierarchy.Advice.RawParityCircuitChecker
import Theoretical.Hierarchy.Advice.RawParityWitness
import Theoretical.Rank.EncodingConsumption

open scoped BigOperators

namespace NPOracle.H2Lowness

open Turing StateTransition StackPhaseLink Polynomial BitOracleTime BitOracleReplay BitEmit
  SATQueryCertificate RawSATBatch TodaExistential.Timed BitOracleCount BinaryResidue
  ThresholdEncoding ActualRankEncoding RawParityWitnessVerifierTM

section ValidParityCircuit

private def validReadResult : Code :=
  .peek (.evaluate .results) (fun r v => { r with bit := v })
    (.branch (fun r => r.bit.isSome)
      (.pop (.evaluate .results) (fun r _ => r) (.push (.evaluate .results) (fun _ => true) .halt))
      (.push (.evaluate .results) (fun _ => false) .halt))

private def validInstructions : Label → Code
  | .prepare l => code preparePhase (RawParityWitnessInputTM.instructions l)
  | .evaluate l => code evaluatePhase (RawCircuitTM.instructions l)
  | .prepared =>
    .branch (fun r => r.prepare.valid)
      (.load (fun _ => {}) (.goto fun _ => .evaluate RawCircuitTM.machine.main))
      (.push (.evaluate .results) (fun _ => false) .halt)
  | .checked =>
    .peek (.prepare .word) (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome)
        (.load (fun _ => {}) (.pop (.evaluate .results) (fun r _ => r)
          (.push (.evaluate .results) (fun _ => false) .halt)))
        validReadResult)
  | .padding => .halt

private def validMachine : FinTM2 :=
  { RawParityWitnessVerifierTM.machine with m := validInstructions }

private def prepLayout (c : RawParityWitnessInputTM.Cfg) : ∀ k, List (Alphabet k)
  | .prepare k => c.stk k
  | .evaluate _ => []

private def prepImage (c : RawParityWitnessInputTM.Cfg) : Cfg :=
  ⟨some (c.l.elim .prepared .prepare), { prepare := c.var }, prepLayout c⟩

private theorem prep_image_eq (c : RawParityWitnessInputTM.Cfg) :
    image preparePhase emptyStacks c = prepImage c := by
  unfold image prepImage
  rw [place_agrees preparePhase (fun _ _ he => Stack.prepare.inj he) emptyStacks (prepLayout c) c.stk]
  · rfl
  · intro _; rfl
  · intro k h; cases k with | prepare k => exact (h ⟨k, rfl⟩).elim | evaluate _ => rfl

private theorem eval_slot_inj : Function.Injective evaluatePhase.slot := by
  intro x y h
  cases x with
  | compiler x => cases x <;> cases y with | compiler y => cases y <;> (cases h; try rfl) | _ => cases h
  | wires | results | displaced => cases y with | compiler y => cases y <;> cases h | _ => cases h <;> rfl

private def evLayout (padding : List Bool) (c : RawCircuitTM.Cfg) : ∀ k, List (Alphabet k)
  | .prepare .word => c.stk (.compiler .source)
  | .prepare .witness => padding
  | .prepare _ => []
  | .evaluate (.compiler .source) => []
  | .evaluate k => c.stk k

private def evImage (padding : List Bool) (c : RawCircuitTM.Cfg) : Cfg :=
  ⟨some (c.l.elim .checked .evaluate), { evaluate := c.var }, evLayout padding c⟩

private theorem ev_image_eq (padding : List Bool) (c : RawCircuitTM.Cfg) :
    image evaluatePhase (evLayout padding (RawCircuitTM.result [] false)) c = evImage padding c := by
  unfold image evImage
  rw [place_agrees evaluatePhase eval_slot_inj _ (evLayout padding c) c.stk]
  · rfl
  · intro k; cases k with | compiler k => cases k <;> rfl | _ => rfl
  · intro k h
    cases k with
    | prepare k => cases k with | word => exact (h ⟨.compiler .source, rfl⟩).elim | _ => rfl
    | evaluate k =>
      cases k with
      | compiler c =>
        cases c <;> first
          | rfl
          | exact (h ⟨.compiler .code, rfl⟩).elim
          | exact (h ⟨.compiler .pending, rfl⟩).elim
          | exact (h ⟨.compiler .operators, rfl⟩).elim
          | exact (h ⟨.compiler .width, rfl⟩).elim
          | exact (h ⟨.compiler .scratch, rfl⟩).elim
          | exact (h ⟨.compiler .outputIndex, rfl⟩).elim
          | exact (h ⟨.compiler .program, rfl⟩).elim
      | wires => exact (h ⟨.wires, rfl⟩).elim
      | results => exact (h ⟨.results, rfl⟩).elim
      | displaced => exact (h ⟨.displaced, rfl⟩).elim

private abbrev VRuns (a b : Cfg) (n : Nat) :=
  Nonempty (EvalsToInTime validMachine.step a (some b) n)

private theorem vThen {a b c : Cfg} {p q : Nat} (h₁ : VRuns a b p) (h₂ : VRuns b c q) :
    VRuns a c (p + q) := by
  obtain ⟨r₁⟩ := h₁; obtain ⟨r₂⟩ := h₂; rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans validMachine.step p q _ _ _ r₁ r₂⟩

private theorem vMono {a b : Cfg} {p q : Nat} (h : VRuns a b p) (hle : p ≤ q) : VRuns a b q := by
  obtain ⟨r⟩ := h; exact ⟨⟨r.toEvalsTo, r.steps_le_m.trans hle⟩⟩

private theorem vValid_parse_end {word body : List Bool} {n : Nat} {q : LocalArithmetization.CoordinateCircuit.CircuitQuery}
    (hu : readUnary word = some (n, body)) (hq : readParityCircuit word = some q) :
    ∃ C : BooleanCircuit n, readCircuit n body = some (C, []) := by
  have hw := encode_parity_circuit_of_read hq
  have hu' : readUnary word = some (q.1, encodeCircuit q.2) := by
    rw [← hw, encodeParityCircuit, readUnary_encode]
  rw [hu, Option.some.injEq, Prod.mk.injEq] at hu'
  obtain ⟨hn, hb⟩ := hu'
  subst n; rw [hb]
  exact ⟨q.2, by simpa using readCircuit_encode q.2 []⟩

private theorem valid_machine_runs (word : List Bool) :
    ∃ finish : Cfg, finish.l = none ∧
      finish.stk (.evaluate .results) = [(readParityCircuit word).isSome] ∧
      VRuns (start word (List.replicate word.length false)) finish (timeBound word.length) := by
  have hstart (w wit : List Bool) :
      prepImage (RawParityWitnessInputTM.start w wit) = start w wit := by
    unfold prepImage start; congr; funext k; cases k with | prepare k => cases k <;> rfl | evaluate _ => rfl
  cases hu : readUnary word with
  | none =>
    obtain ⟨bad, hl, hv, fail⟩ := RawParityWitnessInputTM.reject_missing_word_arity word
      (List.replicate word.length false) hu
    have hf : readParityCircuit word = none := by simp [readParityCircuit, hu]
    have run : VRuns (start word (List.replicate word.length false)) (prepImage bad) (word.length + 1) := by
      have r := embed_run preparePhase (fun _ _ he => Stack.prepare.inj he) (fun _ => rfl)
        emptyStacks RawParityWitnessInputTM.instructions validInstructions (fun _ => rfl) fail
      rwa [prep_image_eq, prep_image_eq, hstart] at r
    let fin : Cfg := TM2.stepAux (.push (.evaluate .results) (fun _ => false) .halt)
      { prepare := bad.var } (prepLayout bad)
    have hstep : validMachine.step (prepImage bad) = some fin := by
      dsimp only [prepImage]; rw [hl]
      change some (cond bad.var.valid _ fin) = some fin
      rw [hv]; rfl
    refine ⟨fin, rfl, by simp [hf, fin, TM2.stepAux, prepLayout],
      vMono (vThen run ⟨⟨⟨1, hstep⟩, le_rfl⟩⟩) (by
        show word.length + 1 + 1 ≤ timeBound word.length; unfold timeBound; omega)⟩
  | some parsed =>
    obtain ⟨n, body⟩ := parsed
    have hword := readUnary_prefix hu
    have hlen : word.length = n + 1 + body.length := by rw [hword, List.length_append, unary_length]
    let x : Transcript n := fun _ => false
    let tail := List.replicate (word.length - n) false
    have hrep : List.replicate word.length false = List.ofFn x ++ tail := by
      have : List.ofFn x = List.replicate n false := by
        apply List.ext_getElem <;> simp [x]
      rw [this, ← List.replicate_add, Nat.add_sub_of_le (by omega)]
    have hprep0 := RawParityWitnessInputTM.prepare_word_assignment n body (List.ofFn x) tail List.length_ofFn
    have hprep : VRuns (start word (List.replicate word.length false))
        (prepImage (RawParityWitnessInputTM.final (RawCircuitTM.input x body) tail)) (4 * n + 2 * body.length + 5) := by
      have r := embed_run preparePhase (fun _ _ he => Stack.prepare.inj he) (fun _ => rfl)
        emptyStacks RawParityWitnessInputTM.instructions validInstructions (fun _ => rfl) hprep0
      rwa [prep_image_eq, prep_image_eq, hstart, ← hword, ← hrep] at r
    have hhand : validMachine.step (prepImage (RawParityWitnessInputTM.final (RawCircuitTM.input x body) tail)) =
        some (evImage tail (initList RawCircuitTM.machine (RawCircuitTM.input x body))) := by
      change some (⟨some (.evaluate RawCircuitTM.machine.main), {},
        prepLayout (RawParityWitnessInputTM.final (RawCircuitTM.input x body) tail)⟩ : Cfg) = _
      unfold evImage; congr 2; funext k
      cases k with | prepare k => cases k <;> rfl | evaluate k => cases k with | compiler k => cases k <;> rfl | _ => rfl
    have hchk (v : RawCircuitTM.Cfg) (hv : v.l = none) :
        validMachine.step (evImage tail v) =
          some (if (v.stk (.compiler .source)).isEmpty then
            if (v.stk .results).isEmpty then
              TM2.stepAux (.push (.evaluate .results) (fun _ => false) .halt) { evaluate := v.var, bit := none } (evLayout tail v)
            else
              TM2.stepAux (.pop (.evaluate .results) (fun r _ => r) (.push (.evaluate .results) (fun _ => true) .halt))
                { evaluate := v.var, bit := (v.stk .results).head? } (evLayout tail v)
          else
            TM2.stepAux (.pop (.evaluate .results) (fun r _ => r) (.push (.evaluate .results) (fun _ => false) .halt))
              {} (evLayout tail v)) := by
      dsimp only [evImage]; rw [hv]
      change some (cond (v.stk (.compiler .source)).head?.isSome _ (cond (v.stk .results).head?.isSome _ _)) = _
      cases h1 : v.stk (.compiler .source) <;> cases h2 : v.stk .results <;>
        (dsimp only [List.head?_nil, List.head?_cons, Option.isSome_none, Option.isSome_some,
          Bool.cond_false, Bool.cond_true, List.isEmpty_nil, List.isEmpty_cons, ↓reduceIte, Bool.false_eq_true];
         try (dsimp only [evLayout]; rw [h2]; rfl);
         try rfl)
    have vOne {a b : Cfg} (h : validMachine.step a = some b) : VRuns a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩
    have load := vThen hprep (vOne hhand)
    have hin : (RawCircuitTM.input x body).length ≤ 2 * word.length := by
      simp only [RawCircuitTM.input, List.length_append, List.length_ofFn, unary_length]; omega
    cases hc : readCircuit n body with
    | none =>
      obtain ⟨bad, hl, hout, reject⟩ := RawCircuitTM.reject_malformed_body hc x
      have re := embed_run evaluatePhase eval_slot_inj (fun _ => rfl)
        (evLayout tail (RawCircuitTM.result [] false)) RawCircuitTM.instructions validInstructions (fun _ => rfl) reject
      rw [ev_image_eq, ev_image_eq] at re
      have complete := vThen load re
      have hf : readParityCircuit word = none := by
        cases he : readParityCircuit word with
        | none => rfl
        | some q => obtain ⟨_, hv⟩ := vValid_parse_end hu he; rw [hc] at hv; cases hv
      have hparse : 3 * n + 3 + FormulaCompilerTM.circuitParseBudget n body.length + 1 ≤
          32 * (2 * word.length + 1) ^ 2 := by
        have hm : (2 * (n + body.length) + 10) * (body.length + 1) ≤
            (4 * word.length + 10) * (word.length + 1) := Nat.mul_le_mul (by omega) (by omega)
        unfold FormulaCompilerTM.circuitParseBudget; nlinarith
      cases hs : bad.stk (.compiler .source) with
      | nil =>
        have hstep := hchk bad hl
        simp only [hs, hout, List.isEmpty_nil, ↓reduceIte] at hstep
        refine ⟨_, rfl, ?_, vMono (vThen complete (vOne hstep)) (by unfold timeBound; omega)⟩
        change Function.update (evLayout tail bad) (.evaluate .results) (false :: bad.stk .results) (.evaluate .results) = _
        simp [hf, hout]
        rfl
      | cons b rest =>
        have hstep := hchk bad hl
        simp only [hs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hstep
        refine ⟨_, rfl, ?_, vMono (vThen complete (vOne hstep)) (by unfold timeBound; omega)⟩
        change Function.update (Function.update (evLayout tail bad) (.evaluate .results) (bad.stk .results).tail)
          (.evaluate .results) (false :: _) (.evaluate .results) = _
        simp [hf, evLayout, hout]
        rfl
    | some parsedC =>
      obtain ⟨C, suffix⟩ := parsedC
      have re := embed_run evaluatePhase eval_slot_inj (fun _ => rfl)
        (evLayout tail (RawCircuitTM.result [] false)) RawCircuitTM.instructions validInstructions (fun _ => rfl)
        (RawCircuitTM.decode_and_evaluate_quadratic hc x).1
      rw [ev_image_eq, ev_image_eq] at re
      have complete := vThen load re
      have hclock : 32 * ((RawCircuitTM.input x body).length + 1) ^ 2 ≤ 32 * (2 * word.length + 1) ^ 2 := by gcongr
      cases suffix with
      | nil =>
        have hq := whole_parity_code_of_parse hu hc
        have hstep := hchk (RawCircuitTM.result [] (C.eval x)) rfl
        simp only [RawCircuitTM.result] at hstep
        refine ⟨_, rfl, ?_, vMono (vThen complete (vOne hstep)) (by unfold timeBound; omega)⟩
        change Function.update (Function.update (evLayout tail (RawCircuitTM.result [] (C.eval x)))
          (.evaluate .results) []) (.evaluate .results) [true] (.evaluate .results) = _
        simp [hq]
      | cons bit rest =>
        have hf : readParityCircuit word = none := by
          cases he : readParityCircuit word with
          | none => rfl
          | some q =>
            obtain ⟨_, hv⟩ := vValid_parse_end hu he
            rw [hc, Option.some.injEq, Prod.mk.injEq] at hv
            exact (List.cons_ne_nil _ _ hv.2).elim
        have hstep := hchk (RawCircuitTM.result (bit :: rest) (C.eval x)) rfl
        simp only [RawCircuitTM.result] at hstep
        refine ⟨_, rfl, ?_, vMono (vThen complete (vOne hstep)) (by unfold timeBound; omega)⟩
        change Function.update (Function.update (evLayout tail (RawCircuitTM.result (bit :: rest) (C.eval x)))
          (.evaluate .results) []) (.evaluate .results) [false] (.evaluate .results) = _
        simp [hf]

private def validVerifier : ThreeBlockTime.Verifier :=
  { RawPorts.verifier with tm := validMachine }

theorem valid_parity_test : Tests (id : List Bool → List Bool) (fun w => (readParityCircuit w).isSome) := by
  let time : Polynomial Nat := X + X + 4 + RawPorts.clock + 1
  let clean := BitMachineClean.machine (Ports.machine validVerifier)
    (BitMachineClean.workSlots (Ports.machine validVerifier))
  let p := BitMachineClean.clock (Ports.machine validVerifier) time
  have clean_run (w : List Bool) :
      let mid := Ports.pack w (List.replicate w.length false) [] []
      Nonempty (TM2OutputsInTime clean mid (some [(readParityCircuit w).isSome]) (p.eval mid.length)) := by
    intro mid
    have hev : validVerifier.runs RawPorts.clock w (List.replicate w.length false) [] []
        (readParityCircuit w).isSome := by
      obtain ⟨d, halt, out, run⟩ := valid_machine_runs w
      have eq : start w (List.replicate w.length false) =
          ⟨some validMachine.main, validMachine.initialState,
            RawPorts.bank w (List.replicate w.length false) [] []⟩ := by
        refine congrArg (TM2.Cfg.mk _ _) ?_
        funext k; rcases k with k | k <;> cases k <;> rfl
      have sz : timeBound w.length = RawPorts.clock.eval w.length := by
        simp only [timeBound, RawPorts.clock, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X, eval_one]
      rw [eq, sz] at run
      exact ⟨d, run, halt, out⟩
    obtain ⟨d, ⟨steps⟩, halt, out⟩ := Ports.simulate validVerifier hev
    have hw : w.length ≤ mid.length := by
      simp only [mid, Ports.pack, List.length_append, Ports.packet_length, List.length_replicate, List.length_nil]
      omega
    have ticks : w.length + (List.replicate w.length false).length + ([] : List Bool).length +
        ([] : List Bool).length + 4 + RawPorts.clock.eval w.length + 1 ≤ time.eval mid.length := by
      refine le_trans ?_ (nat_polynomial_eval_monotone time hw)
      simp [time]
    have h := BitMachineClean.clean_clock (Ports.machine validVerifier) mid d (time.eval mid.length)
      ⟨⟨steps.toEvalsTo, steps.steps_le_m.trans ticks⟩⟩ halt
    rw [out] at h
    have h' : Nonempty (TM2OutputsInTime clean mid (some [(readParityCircuit w).isSome])
        (time.eval mid.length + (BitMachineClean.workSlots (Ports.machine validVerifier)).length *
          (mid.length + time.eval mid.length * StackRunSize.machineBound (Ports.machine validVerifier) + 1) + 3)) := by
      convert h using 2
      change some [(readParityCircuit w).isSome] = some [cast _ (readParityCircuit w).isSome]
      rfl
    simpa only [p, BitMachineClean.clock, eval_add, eval_mul, eval_C, eval_X, eval_ofNat, eval_one] using h'
  have inp := Writes.input (id : List Bool → List Bool)
  have e := Ports.packet_writer (Writes.fixed (id : List Bool → List Bool) [])
  obtain ⟨G, hG⟩ := (Ports.packet_writer inp).append
    ((Ports.packet_writer (Batch.false_writer inp.length)).append (e.append e))
  let A := timedGenerator G
  let M := BitMachineCompose.machine A.tm clean A.outputAlphabet (Equiv.refl Bool)
  let b := BitMachineCompose.sizeBound A
  let H : Generator :=
    { machine := M
      inputBool := G.inputBool
      outputBool := rfl
      generate := fun w => [(readParityCircuit w).isSome]
      clock := G.clock + p.comp b + 2 * b + 4
      runs := by
        intro u
        have second : Nonempty (TM2OutputsInTime clean ((G.generate u).map (Equiv.refl Bool).symm)
            (some [(readParityCircuit u).isSome]) (p.eval (G.generate u).length)) := by
          erw [List.map_id, show G.generate u = Ports.pack u (List.replicate u.length false) [] [] from hG u]
          exact clean_run u
        obtain ⟨s⟩ := second
        have run := BitMachineCompose.run_compose (A := A.tm) (B := clean)
          (out := A.outputAlphabet) (inp := Equiv.refl Bool)
          (u.map (Equiv.cast G.inputBool).symm) (G.generate u) [(readParityCircuit u).isSome]
          (G.clock.eval u.length) (p.eval (G.generate u).length)
          (A.outputsFun u) s
        erw [BitOracleAppendInput.map_asTape G.inputBool u] at run
        refine ⟨⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩⟩
        have le := BitMachineCompose.output_length A u
        simp only [eval_add, eval_comp, eval_mul, eval_ofNat]
        exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
          (nat_polynomial_eval_monotone p le)) (Nat.mul_le_mul_left 2 le)) le_rfl }
  exact ⟨H, fun _ => rfl⟩

end ValidParityCircuit

section PadParity

private theorem encodeFormula_rename_val {n m : Nat} (f : Fin n → Fin m)
    (hf : ∀ i, (f i).val = i.val) (φ : UnboundedFormula (Fin n)) :
    encodeFormula (φ.renameInputs f) = encodeFormula φ := by
  induction φ with
  | literal b => rfl
  | input i => simp [UnboundedFormula.renameInputs, encodeFormula, hf]
  | neg p ih => simp [UnboundedFormula.renameInputs, encodeFormula, ih]
  | all ch ih =>
    simp only [UnboundedFormula.renameInputs, encodeFormula]
    congr 1; apply List.flatMap_congr; intro i _; exact ih i
  | any ch ih =>
    simp only [UnboundedFormula.renameInputs, encodeFormula]
    congr 1; apply List.flatMap_congr; intro i _; exact ih i

private theorem padCircuit_encode {n : Nat} (C : BooleanCircuit n) (a b : Nat) :
    encodeCircuit (padCircuit C a b) =
      unary (C.gateCount + (a + b)) ++ unary C.output.val ++
      encodeFields (fun i => encodeFormula (C.gate i)) ++
      List.replicate (3 * a) false ++ (List.replicate b ([true, false, false, false] : List Bool)).flatten := by
  have hfields : encodeFields (fun i => encodeFormula ((padCircuit C a b).gate i)) =
      encodeFields (fun i => encodeFormula (C.gate i)) ++
      List.replicate (3 * a) false ++ (List.replicate b ([true, false, false, false] : List Bool)).flatten := by
    have hsplit : ∀ (p q : Nat) (g : Fin (p + q) → List Bool),
        encodeFields g = encodeFields (fun i : Fin p => g (i.castAdd q)) ++
          encodeFields (fun i : Fin q => g (i.natAdd p)) := by
      intro p q g
      induction q with
      | zero => simp [encodeFields]
      | succ q ih =>
        simp only [encodeFields, Nat.add_succ, List.finRange_succ_last, List.flatMap_append,
          List.flatMap_singleton, List.flatMap_map, ← List.append_assoc]
        exact congrArg (· ++ g (Fin.last (p + q))) (ih (fun i => g i.castSucc))
    have hconst : ∀ (k : Nat) (xs : List Bool),
        encodeFields (fun _ : Fin k => xs) = (List.replicate k xs).flatten := by
      intro k xs
      induction k with
      | zero => rfl
      | succ k ih => simp [encodeFields, List.finRange_succ, List.flatMap_map, List.replicate_succ] at ih ⊢; exact ih
    have hrep3 : (List.replicate a ([false, false, false] : List Bool)).flatten =
        List.replicate (3 * a) false := by
      induction a with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm, List.replicate_add]
        rfl
    change encodeFields (fun i : Fin (C.gateCount + (a + b)) => encodeFormula ((padCircuit C a b).gate i)) = _
    rw [hsplit C.gateCount (a + b), hsplit a b, ← List.append_assoc]
    congr 1
    · congr 1
      · apply List.flatMap_congr; intro i _
        simp only [padCircuit, Fin.val_castAdd, dite_eq_left i.isLt]
        exact encodeFormula_rename_val _ (fun _ => rfl) (C.gate i)
      · rw [← hrep3, ← hconst]
        apply List.flatMap_congr; intro i _
        have h1 : ¬ (C.gateCount + i.val < C.gateCount) := by omega
        have h2 : C.gateCount + i.val < C.gateCount + a := by omega
        simp [padCircuit, h1, h2, encodeFormula]
    · rw [← hconst]
      apply List.flatMap_congr; intro i _
      have h1 : ¬ (C.gateCount + (a + i.val) < C.gateCount) := by omega
      have h2 : ¬ (C.gateCount + (a + i.val) < C.gateCount + a) := by omega
      simp [padCircuit, h1, h2, encodeFormula, unary]
  simp only [encodeCircuit, padCircuit, List.append_assoc] at hfields ⊢
  simpa only [List.append_assoc] using congrArg (unary (C.gateCount + (a + b)) ++ unary C.output.val ++ ·) hfields

private theorem values_castSucc {n : Nat} (C : BooleanCircuit n) (x : Transcript n)
    {k : Nat} (hk : k + 1 ≤ C.gateCount) (j : Fin (n + k)) :
    C.values x (k + 1) hk ⟨j.val, by have := j.isLt; omega⟩ =
      C.values x k (Nat.le_of_succ_le hk) j := by
  change @Fin.snoc _ (fun _ => Bool) (C.values x k (Nat.le_of_succ_le hk)) _ j.castSucc = _
  exact @Fin.snoc_castSucc _ (fun _ => Bool) _ _ j

private theorem values_last {n : Nat} (C : BooleanCircuit n) (x : Transcript n)
    {k : Nat} (hk : k + 1 ≤ C.gateCount) :
    C.values x (k + 1) hk ⟨n + k, by omega⟩ =
      (C.gate ⟨k, hk⟩).eval (C.values x k (Nat.le_of_succ_le hk)) := by
  change @Fin.snoc _ (fun _ => Bool) (C.values x k (Nat.le_of_succ_le hk)) _ (Fin.last (n + k)) = _
  exact @Fin.snoc_last _ (fun _ => Bool) _ _

private theorem padCircuit_eval {n : Nat} (C : BooleanCircuit n) (a b : Nat) (x : Transcript n) :
    (padCircuit C a b).eval x = C.eval x := by
  have hpref : ∀ (k : Nat) (hk : k ≤ C.gateCount) (j : Fin (n + k)),
      (padCircuit C a b).values x k (hk.trans (Nat.le_add_right _ _)) j = C.values x k hk j := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hk j
      simp only [BooleanCircuit.values]
      have heq : (padCircuit C a b).values x k (Nat.le_of_succ_le (hk.trans (Nat.le_add_right _ _))) =
          C.values x k (Nat.le_of_succ_le hk) := funext fun t => ih (Nat.le_of_succ_le hk) t
      have hgate_eq : (padCircuit C a b).gate ⟨k, hk.trans (Nat.le_add_right _ _)⟩ =
          (C.gate ⟨k, hk⟩).renameInputs (fun t => ⟨t.val, t.isLt⟩) := by
        simp [padCircuit, show k < C.gateCount from hk]
      rw [hgate_eq, UnboundedFormula.rename_inputs_eval, heq]
  have hkeep : ∀ (m : Nat) (hm : m ≤ a + b) (j : Fin (n + C.gateCount)),
      (padCircuit C a b).values x (C.gateCount + m) (Nat.add_le_add_left hm _)
        ⟨j.val, by have := j.isLt; omega⟩ =
      (padCircuit C a b).values x C.gateCount (Nat.le_add_right _ _) j := by
    intro m
    induction m with
    | zero => intro _ j; rfl
    | succ m ih =>
      intro hm j
      have hj : j.val < n + (C.gateCount + m) := by have := j.isLt; omega
      have hle' : C.gateCount + m + 1 ≤ (padCircuit C a b).gateCount := by dsimp [padCircuit]; omega
      exact (values_castSucc (padCircuit C a b) x hle' ⟨j.val, hj⟩).trans (ih (Nat.le_of_succ_le hm) j)
  exact (hkeep (a + b) le_rfl C.output).trans (hpref C.gateCount le_rfl C.output)

theorem padParity_length (m : Nat) (w : List Bool) : (padParity m w).length = m + 15 := by
  unfold padParity
  split
  · rename_i hle
    cases hq : readParityCircuit w with
    | none => simp
    | some q =>
      have hw := encode_parity_circuit_of_read hq
      simp only [encodeParityCircuit, padCircuit_encode, List.length_append, unary_length,
        List.length_replicate, List.length_flatten, List.map_replicate, List.sum_replicate,
        List.length_cons, List.length_nil, smul_eq_mul]
      have hwl : w.length = q.1 + 1 + (q.2.gateCount + 1 + (q.2.output.val + 1 +
          (encodeFields (fun i => encodeFormula (q.2.gate i))).length)) := by
        rw [← hw]; simp [encodeParityCircuit, encodeCircuit, unary_length]
      omega
  · simp

theorem padParity_parity {m : Nat} {w : List Bool} (hle : w.length ≤ m) :
    wordCircuitParity (padParity m w) = wordCircuitParity w := by
  have hall_ones : readParityCircuit (List.replicate (m + 15) true) = none := by
    have hr : ∀ k, readUnary (List.replicate k true) = none := by
      intro k; induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, readUnary, ih]
    simp [readParityCircuit, hr]
  simp only [padParity, ite_eq_left hle]
  cases hq : readParityCircuit w with
  | none => simp [wordCircuitParity, hq, hall_ones]
  | some q =>
    simp only [wordCircuitParity, hq, read_parity_circuit_encode]
    unfold circuitParity
    simp only [padCircuit_eval]

theorem padParity_writer {X : Type} {s w : X → List Bool} {m : X → Nat}
    (hm : Counts s m) (hw : Writes s w) :
    Writes s (fun a => padParity (m a) (w a)) := by
  let ok (a : X) : Bool := decide ((w a).length ≤ m a) && (readParityCircuit (w a)).isSome
  have hok : Tests s ok := (hw.length.le hm).and (valid_parity_test.pull w hw)
  have hn : Counts s (fun a => (indexOnes.apply false (w a)).length) := hw.ones
  have hrest1 := hw.drop (hn.add (Counts.constant s 1))
  have hd : Counts s (fun a => m a + 15 - (w a).length) := (hm.add (Counts.constant s 15)).sub hw.length
  have hb : Counts s (fun a => (m a + 15 - (w a).length) % 4) := hd.mod (Counts.constant s 4)
  have ha : Counts s (fun a => (m a + 15 - (w a).length - 5 * ((m a + 15 - (w a).length) % 4)) / 4) :=
    (hd.sub ((Counts.constant s 5).mul hb)).div (Counts.constant s 4)
  have h3a := Batch.false_writer ((Counts.constant s 3).mul ha)
  have h4b : Writes s (fun a => (List.replicate ((m a + 15 - (w a).length) % 4)
      ([true, false, false, false] : List Bool)).flatten) := by
    refine (Writes.rows hb (fun _ _ => [true, false, false, false]) (Writes.fixed _ _)).eq fun a => ?_
    generalize (m a + 15 - (w a).length) % 4 = k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.finRange_succ, List.flatMap_map, List.replicate_succ] at ih ⊢; exact ih
  have hgood := (((hn.unary.append (ha.add hb)).append hrest1).append h3a).append h4b
  have hbad := hm.add (Counts.constant s 15)
  refine (Writes.branch hok hgood hbad).eq fun a => ?_
  by_cases hle : (w a).length ≤ m a
  · cases hq : readParityCircuit (w a) with
    | none => simp [ok, hle, hq, padParity]
    | some q =>
      have hew := encode_parity_circuit_of_read hq
      have hni : (indexOnes.apply false (w a)).length = q.1 := by
        rw [← hew, encodeParityCircuit, first_ones, List.length_replicate]
      have hr1 : (w a).drop ((indexOnes.apply false (w a)).length + 1) = encodeCircuit q.2 := by
        rw [hni, ← hew, encodeParityCircuit, ← unary_length, List.drop_append_length]
      simp only [ok, hle, hq, decide_true, Option.isSome_some, Bool.and_true, ite_true, padParity]
      rw [hr1, hni, encodeParityCircuit, padCircuit_encode, encodeCircuit]
      simp only [unary, List.append_assoc, List.cons_append, List.nil_append]
      congr 2
      simp only [← List.append_assoc, ← List.replicate_add]
      rw [Nat.add_comm q.2.gateCount]
  · simp [ok, hle, padParity]

end PadParity

section SelfReducibility

private def restrictFormula (b : Bool) {n : Nat} : UnboundedFormula (Fin (n + 1)) → UnboundedFormula (Fin n)
  | .literal c => .literal c
  | .input i => Fin.cases (.literal b) UnboundedFormula.input i
  | .neg p => .neg (restrictFormula b p)
  | .all ch => .all (fun i => restrictFormula b (ch i))
  | .any ch => .any (fun i => restrictFormula b (ch i))

private theorem restrictFormula_eval (b : Bool) {n : Nat} (φ : UnboundedFormula (Fin (n + 1)))
    (x : Transcript n) : (restrictFormula b φ).eval x = φ.eval (Fin.cons b x) := by
  induction φ with
  | literal c => rfl
  | input i => refine Fin.cases rfl (fun _ => rfl) i
  | neg p ih => simp [restrictFormula, ih]
  | all ch ih =>
    simp only [restrictFormula, UnboundedFormula.eval, UnboundedFormula.lower, BoolFormula.eval_all,
      List.all_map]
    congr 1; funext i; exact ih i
  | any ch ih =>
    simp only [restrictFormula, UnboundedFormula.eval, UnboundedFormula.lower, BoolFormula.eval_any,
      List.any_map]
    congr 1; funext i; exact ih i

private theorem restrictFormula_len (b : Bool) {n : Nat} (φ : UnboundedFormula (Fin (n + 1))) :
    (encodeFormula (restrictFormula b φ)).length ≤ (encodeFormula φ).length := by
  induction φ with
  | literal c => exact le_rfl
  | input i =>
    refine Fin.cases (by simp [restrictFormula, encodeFormula, unary]) (fun j => ?_) i
    simp [restrictFormula, encodeFormula, unary_length]
  | neg p ih => simp only [restrictFormula, encodeFormula, List.length_append]; omega
  | all ch ih | any ch ih =>
    simp only [restrictFormula, encodeFormula, List.length_append, List.length_flatMap]
    refine Nat.add_le_add_left ?_ _
    exact List.sum_le_sum fun i _ => ih i

private def restrictCircuit (b : Bool) {n : Nat} (C : BooleanCircuit (n + 1))
    {o : Nat} (ho : C.output.val = o + 1) : BooleanCircuit n where
  gateCount := C.gateCount
  gate i := restrictFormula b ((C.gate i).renameInputs (fun j => ⟨j.val, by have := j.isLt; omega⟩))
  output := ⟨o, by have := C.output.isLt; omega⟩

private theorem restrictCircuit_eval (b : Bool) {n : Nat} (C : BooleanCircuit (n + 1))
    {o : Nat} (ho : C.output.val = o + 1) (x : Transcript n) :
    (restrictCircuit b C ho).eval x = C.eval (Fin.cons b x) := by
  have hval : ∀ (k : Nat) (hk : k ≤ C.gateCount) (j : Fin (n + k)),
      (restrictCircuit b C ho).values x k hk j =
        C.values (Fin.cons b x) k hk ⟨j.val + 1, by have := j.isLt; omega⟩ := by
    intro k
    induction k with
    | zero => intro _ j; rfl
    | succ k ih =>
      intro hk j
      have h0 : ∀ (r : Nat) (hr : r ≤ C.gateCount),
          C.values (Fin.cons b x) r hr ⟨0, by omega⟩ = b := by
        intro r
        induction r with
        | zero => intro _; rfl
        | succ r ihr =>
          intro hr
          exact (values_castSucc C (Fin.cons b x) hr ⟨0, by omega⟩).trans (ihr (Nat.le_of_succ_le hr))
      have hgate : ((restrictCircuit b C ho).gate ⟨k, hk⟩).eval
          ((restrictCircuit b C ho).values x k (Nat.le_of_succ_le hk)) =
          (C.gate ⟨k, hk⟩).eval (C.values (Fin.cons b x) k (Nat.le_of_succ_le hk)) := by
        simp only [restrictCircuit, restrictFormula_eval, UnboundedFormula.rename_inputs_eval]
        congr 1; funext t
        rcases t with ⟨_ | m, hm⟩
        · change @Fin.cons _ (fun _ => Bool) b ((restrictCircuit b C ho).values x k (Nat.le_of_succ_le hk)) 0 = _
          rw [Fin.cons_zero]
          exact (h0 k (Nat.le_of_succ_le hk)).symm
        · have hm' : m < n + k := by omega
          change @Fin.cons _ (fun _ => Bool) b ((restrictCircuit b C ho).values x k (Nat.le_of_succ_le hk)) (Fin.succ ⟨m, hm'⟩) = _
          rw [Fin.cons_succ]
          exact ih (Nat.le_of_succ_le hk) ⟨m, hm'⟩
      by_cases hlt : j.val < n + k
      · have hlt' : j.val + 1 < n + 1 + k := by omega
        exact (values_castSucc (restrictCircuit b C ho) x hk ⟨j.val, hlt⟩).trans
          ((ih (Nat.le_of_succ_le hk) ⟨j.val, hlt⟩).trans
            (values_castSucc C (Fin.cons b x) hk ⟨j.val + 1, hlt'⟩).symm)
      · have hjlt := j.isLt
        have hjeq : j = ⟨n + k, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq]
        refine (values_last (restrictCircuit b C ho) x hk).trans (hgate.trans ?_)
        convert (values_last C (Fin.cons b x) hk).symm using 2
        exact Fin.ext (by dsimp; omega)
  have h := hval C.gateCount le_rfl (restrictCircuit b C ho).output
  refine h.trans ?_
  unfold BooleanCircuit.eval
  congr 1
  exact Fin.ext ho.symm

private theorem circuit_eval_zero_output {n : Nat} (C : BooleanCircuit (n + 1))
    (ho : C.output.val = 0) (x : Transcript (n + 1)) : C.eval x = x 0 := by
  suffices ∀ (k : Nat) (hk : k ≤ C.gateCount), C.values x k hk ⟨0, by omega⟩ = x 0 by
    exact (congrArg (C.values x C.gateCount le_rfl) (Fin.ext ho)).trans (this C.gateCount le_rfl)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    exact (values_castSucc C x hk ⟨0, by omega⟩).trans (ih (Nat.le_of_succ_le hk))

private theorem parity_zero_output {n : Nat} (C : BooleanCircuit (n + 1)) (ho : C.output.val = 0) :
    circuitParity C = decide (n = 0) := by
  unfold circuitParity
  simp_rw [circuit_eval_zero_output C ho]
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Bool.false_eq_true, ↓reduceIte,
    indicator, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, smul_eq_mul, mul_one, Nat.add_zero]
  cases n with
  | zero => decide
  | succ n =>
    rw [pow_succ, Nat.mul_mod_left]
    simp

private theorem parity_shannon {n : Nat} (C : BooleanCircuit (n + 1)) {o : Nat} (ho : C.output.val = o + 1) :
    circuitParity C =
      Bool.xor (circuitParity (restrictCircuit false C ho))
        (circuitParity (restrictCircuit true C ho)) := by
  unfold circuitParity
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, restrictCircuit_eval]
  set a := ∑ x, indicator (C.eval (Fin.cons true x) = true) 1
  set b := ∑ x, indicator (C.eval (Fin.cons false x) = true) 1
  rw [Nat.add_mod]
  have ha : a % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb : b % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize a % 2 = ma at ha ⊢
  generalize b % 2 = mb at hb ⊢
  have hma : ma = 0 ∨ ma = 1 := by omega
  have hmb : mb = 0 ∨ mb = 1 := by omega
  rcases hma with rfl | rfl <;> rcases hmb with rfl | rfl <;> rfl

private inductive RState
  | tag | tagF | lit | tagFT | inp0 | tagT | tagTx | copyUnary
  deriving DecidableEq

private instance : Fintype RState :=
  Fintype.ofEquiv (Fin 8)
    { toFun := fun
        | 0 => .tag | 1 => .tagF | 2 => .lit | 3 => .tagFT
        | 4 => .inp0 | 5 => .tagT | 6 => .tagTx | 7 => .copyUnary
      invFun := fun
        | .tag => 0 | .tagF => 1 | .lit => 2 | .tagFT => 3
        | .inp0 => 4 | .tagT => 5 | .tagTx => 6 | .copyUnary => 7
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by cases s <;> rfl }

private def rStep (b : Bool) : RState → Bool → RState × Option Bool × Option Bool
  | .tag, false => (.tagF, some false, none)
  | .tag, true => (.tagT, some true, none)
  | .tagF, false => (.lit, some false, none)
  | .tagF, true => (.tagFT, none, none)
  | .lit, c => (.tag, some c, none)
  | .tagFT, true => (.tag, some true, some true)
  | .tagFT, false => (.inp0, none, none)
  | .inp0, false => (.tag, some false, some b)
  | .inp0, true => (.copyUnary, some true, some false)
  | .tagT, c => (.tagTx, some c, none)
  | .tagTx, c => (.copyUnary, some c, none)
  | .copyUnary, true => (.copyUnary, some true, none)
  | .copyUnary, false => (.tag, some false, none)

private def rScan (b : Bool) (s : RState) : List Bool → List Bool
  | [] => []
  | x :: xs =>
    let r := rStep b s x
    r.2.1.toList ++ r.2.2.toList ++ rScan b r.1 xs

private theorem rScan_copyUnary (b : Bool) (k : Nat) (rest : List Bool) :
    rScan b .copyUnary (unary k ++ rest) = unary k ++ rScan b .tag rest := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (List.cons true) ih

private theorem rScan_formula (b : Bool) {n : Nat} (φ : UnboundedFormula (Fin (n + 1)))
    (rest : List Bool) :
    rScan b .tag (encodeFormula φ ++ rest) = encodeFormula (restrictFormula b φ) ++ rScan b .tag rest := by
  induction φ generalizing rest with
  | literal c => rfl
  | input i =>
    refine Fin.cases rfl (fun j => ?_) i
    change false :: true :: false :: rScan b .copyUnary (unary j.val ++ rest) = _
    rw [rScan_copyUnary]; rfl
  | neg p ih =>
    change false :: true :: true :: rScan b .tag (encodeFormula p ++ rest) = _
    rw [ih]; rfl
  | all ch ih =>
    simp only [encodeFormula, List.cons_append, List.nil_append, rScan, rStep, Option.toList,
      List.append_assoc, restrictFormula]
    rw [rScan_copyUnary]
    congr 4
    have hlist : ∀ (ls : List (Fin _)),
        rScan b .tag (ls.flatMap (fun i => encodeFormula (ch i)) ++ rest) =
          ls.flatMap (fun i => encodeFormula (restrictFormula b (ch i))) ++ rScan b .tag rest := by
      intro ls
      induction ls with
      | nil => rfl
      | cons i ls ihs => rw [List.flatMap_cons, List.append_assoc, ih, ihs, List.flatMap_cons, List.append_assoc]
    exact hlist (List.finRange _)
  | any ch ih =>
    simp only [encodeFormula, List.cons_append, List.nil_append, rScan, rStep, Option.toList,
      List.append_assoc, restrictFormula]
    rw [rScan_copyUnary]
    congr 4
    have hlist : ∀ (ls : List (Fin _)),
        rScan b .tag (ls.flatMap (fun i => encodeFormula (ch i)) ++ rest) =
          ls.flatMap (fun i => encodeFormula (restrictFormula b (ch i))) ++ rScan b .tag rest := by
      intro ls
      induction ls with
      | nil => rfl
      | cons i ls ihs => rw [List.flatMap_cons, List.append_assoc, ih, ihs, List.flatMap_cons, List.append_assoc]
    exact hlist (List.finRange _)

private theorem rScan_fields (b : Bool) {m : Nat} {w : Fin m → Nat}
    (g : ∀ i : Fin m, UnboundedFormula (Fin (w i + 1))) :
    rScan b .tag (encodeFields (fun i => encodeFormula (g i))) =
      encodeFields (fun i => encodeFormula (restrictFormula b (g i))) := by
  have hlist : ∀ (ls : List (Fin m)),
      rScan b .tag (ls.flatMap (fun i => encodeFormula (g i))) =
        ls.flatMap (fun i => encodeFormula (restrictFormula b (g i))) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons i ls ih => rw [List.flatMap_cons, rScan_formula, ih, List.flatMap_cons]
  exact hlist (List.finRange m)

private def rTable (b : Bool) : BitStream.Table where
  State := RState × Option (Option Bool)
  finite := inferInstance
  start := (.tag, none)
  read st x :=
    match st.2 with
    | none =>
      let r := rStep b st.1 x
      ((r.1, some r.2.2), r.2.1)
    | some ob =>
      ((st.1, none), ob)
  stop _ := none

private theorem rTable_scan (b : Bool) (s : RState) (w : List Bool) :
    (rTable b).scan (s, none) (w.flatMap fun x => [x, false]) = rScan b s w := by
  induction w generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, BitStream.Table.scan, rTable, rScan]
    cases h1 : (rStep b s x).2.1 <;> cases h2 : (rStep b s x).2.2 <;>
      simp only [Option.toList, List.cons_append, List.nil_append]
    · exact ih _
    · exact congrArg (List.cons _) (ih _)
    · exact congrArg (List.cons _) (ih _)
    · exact congrArg (fun l => _ :: _ :: l) (ih _)

private theorem rScan_writer (b : Bool) {X : Type} {s v : X → List Bool} (hv : Writes s v) :
    Writes s (fun a => rScan b .tag (v a)) := by
  let n (a : X) := (v a).length
  have bits : Writes s (fun a => List.ofFn (v a).get) := hv.eq fun a => by simp
  have d := Tests.digit (f := fun z : Rows n => (v z.1).get) (bits.row n) (fun z => z.2) (Counts.column s n)
  have hpad : Writes s (fun a => (v a).flatMap fun x => [x, false]) := by
    refine (Writes.rows hv.length (fun a i => [(v a).get i, false]) (d.append (Writes.fixed _ [false]))).eq fun a => ?_
    conv => rhs; arg 2; rw [show v a = (List.finRange (v a).length).map (v a).get by rw [← List.ofFn_eq_map]; simp]
    rw [List.flatMap_map]
  exact (hpad.map (stream (rTable b) false)).eq fun a => rTable_scan b .tag (v a)

/-- Raw parity circuit language is word-decreasing self-reducible via Shannon
expansion on the first circuit input bit. -/
theorem parity_self_reducible : SelfReducible parityLanguage := by
  let inSrc (w : List Bool) := frame w []
  have hfw : Writes inSrc id :=
    (read_frame (s := inSrc) (w := id) (r := fun _ => []) (Writes.input inSrc)).1
  have hval : Tests inSrc (fun w => (readParityCircuit w).isSome) := valid_parity_test.pull id hfw
  have hn := hfw.ones
  have hb1 := hfw.drop (hn.add (Counts.constant _ 1))
  have hg := hb1.ones
  have hb2 := hb1.drop (hg.add (Counts.constant _ 1))
  have ho := hb2.ones
  have hforms := hb2.drop (ho.add (Counts.constant _ 1))
  let isRec (w : List Bool) : Bool :=
    (readParityCircuit w).isSome &&
      decide (0 < (indexOnes.apply false w).length) &&
      decide (0 < (indexOnes.apply false ((w.drop ((indexOnes.apply false w).length + 1)).drop
        ((indexOnes.apply false (w.drop ((indexOnes.apply false w).length + 1))).length + 1))).length)
  have hrec : Tests inSrc isRec :=
    (hval.and ((Counts.constant _ 0).lt hn)).and ((Counts.constant _ 0).lt ho)
  let mkQ (b : Bool) (w : List Bool) : List Bool :=
    let n := (indexOnes.apply false w).length
    let b1 := w.drop (n + 1)
    let g := (indexOnes.apply false b1).length
    let b2 := b1.drop (g + 1)
    let o := (indexOnes.apply false b2).length
    let forms := b2.drop (o + 1)
    unary (n - 1) ++ unary g ++ unary (o - 1) ++ rScan b .tag forms
  have hmkQ (b : Bool) : Writes inSrc (mkQ b) :=
    (((hn.sub (Counts.constant _ 1)).unary.append hg.unary).append
      (ho.sub (Counts.constant _ 1)).unary).append (rScan_writer b hforms)
  have hpairQ : Writes inSrc (fun w => frameWords [mkQ false w, mkQ true w]) := by
    let pair (w : List Bool) (i : Fin 2) : List Bool := if i.val = 0 then mkQ false w else mkQ true w
    refine (writes_frameWords (Counts.constant _ 2) pair ?_).eq fun w => by simp [pair, List.ofFn_succ]
    exact (Writes.branch ((Counts.column _ _).equal (Counts.constant _ 0))
      ((hmkQ false).row _) ((hmkQ true).row _)).eq fun z => by
        rcases z with ⟨w, ⟨_ | j, hj⟩⟩ <;> simp [pair]
  obtain ⟨G, hG⟩ := Writes.branch hrec hpairQ (Writes.fixed _ (frameWords []))
  let qList (w : List Bool) : List (List Bool) :=
    if isRec w then [mkQ false w, mkQ true w] else []
  have hGq (w : List Bool) : G.generate (frame w []) = frameWords (qList w) := by
    have e := hG w; dsimp only [inSrc, id_eq] at e; rw [e]
    unfold qList; split <;> rfl
  let pDom := List Bool × List Bool
  let ps (z : pDom) := frame z.1 z.2
  obtain ⟨hpw, hpr⟩ := read_frame (s := ps) (w := Prod.fst) (r := Prod.snd) (Writes.input ps)
  have hpval : Tests ps (fun z => (readParityCircuit z.1).isSome) := valid_parity_test.pull Prod.fst hpw
  have hpn := hpw.ones
  have hpb1 := hpw.drop (hpn.add (Counts.constant _ 1))
  have hpg := hpb1.ones
  have hpb2 := hpb1.drop (hpg.add (Counts.constant _ 1))
  have hpo := hpb2.ones
  have hprec : Tests ps (fun z => isRec z.1) :=
    (hpval.and ((Counts.constant _ 0).lt hpn)).and ((Counts.constant _ 0).lt hpo)
  have hxor := (hpr.bit (Counts.constant _ 0)).xor (hpr.bit (Counts.constant _ 1))
  have hpev0 : Tests ps (fun z => rawParityWitness z.1 (fun _ => false)) := by
    refine RawPorts.check (x := fun z : pDom => fun _ => false) hpw ?_
    exact (Batch.false_writer hpw.length).eq fun z => by apply List.ext_getElem <;> simp
  have hpn0 := hpn.equal (Counts.constant _ 0)
  have hpn1 := hpn.equal (Counts.constant _ 1)
  have hbase_br := Writes.branch hpn0 hpev0 hpn1
  have hvalid_br := Writes.branch hprec hxor hbase_br
  obtain ⟨H, hH⟩ := Writes.branch hpval hvalid_br (Writes.fixed _ [false])
  obtain ⟨M₀, rawTime, hM₀⟩ := nonadaptive_machine G H
  obtain ⟨F, hF⟩ := Writes.pair (Writes.input (id : List Bool → List Bool)) (Writes.fixed _ [])
  let M := BitOraclePrecompose.machine (timedGenerator F).tm (timedGenerator F).inputAlphabet
    (timedGenerator F).outputAlphabet M₀
  let frameLen : Polynomial Nat := 2 * X + 1
  let totalTime : Polynomial Nat := F.clock + rawTime.comp frameLen + 2 * frameLen + 4
  refine ⟨M, totalTime, List.length, fun w => ⟨qList w, ?_, ?_⟩⟩
  · have htr0 := hM₀ (characteristic parityLanguage) (frame w []) (qList w) (hGq w)
    obtain ⟨c, tr0, stop0, out0⟩ := htr0
    have hFw : F.generate w = frame w [] := hF w
    have hfl : (frame w []).length = frameLen.eval w.length := by
      simp only [frame, List.append_nil, List.length_append, unary_length, frameLen,
        eval_add, eval_mul, eval_ofNat, eval_X, eval_one]; omega
    have hfirst : TM2OutputsInTime (timedGenerator F).tm
        (w.map (timedGenerator F).inputAlphabet.symm)
        (some ((frame w []).map (timedGenerator F).outputAlphabet.symm)) (F.clock.eval w.length) := by
      rw [← hFw]; exact (timedGenerator F).outputsFun w
    have hfull := BitOraclePrecompose.precompose_trace (A := (timedGenerator F).tm) (B := M₀)
      (oracle := characteristic parityLanguage) (input := (timedGenerator F).inputAlphabet)
      (output := (timedGenerator F).outputAlphabet) (w.map (timedGenerator F).inputAlphabet.symm)
        (frame w []) c stop0 _ _ (qList w) hfirst tr0
    have hframe_app : frame w [] ++ (qList w).map (characteristic parityLanguage) =
        frame w ((qList w).map (characteristic parityLanguage)) := by simp [frame, List.append_assoc]
    have hchar : ∀ u, characteristic parityLanguage u = wordCircuitParity u := fun u =>
      Bool.eq_iff_iff.mpr (@decide_eq_true_iff (parityLanguage u) (Classical.propDecidable _))
    have hHval : H.generate (frame w [] ++ (qList w).map (characteristic parityLanguage)) =
        [characteristic parityLanguage w] := by
      rw [hframe_app, hchar]
      have eh := hH (w, (qList w).map (characteristic parityLanguage))
      dsimp only [ps] at eh
      rw [eh]
      cases hqw : readParityCircuit w with
      | none => simp [hqw, wordCircuitParity]
      | some q =>
        obtain ⟨n, C⟩ := q
        have hew := encode_parity_circuit_of_read hqw
        have hni : (indexOnes.apply false w).length = n := by
          rw [← hew, encodeParityCircuit, first_ones, List.length_replicate]
        have hb1e : w.drop (n + 1) = encodeCircuit C := by
          rw [← hew, encodeParityCircuit, ← unary_length, List.drop_append_length]
        have hgi : (indexOnes.apply false (encodeCircuit C)).length = C.gateCount := by
          rw [encodeCircuit, List.append_assoc, first_ones, List.length_replicate]
        have hb2e : (encodeCircuit C).drop (C.gateCount + 1) =
            unary C.output.val ++ encodeFields (fun i => encodeFormula (C.gate i)) := by
          rw [encodeCircuit, List.append_assoc, ← unary_length, List.drop_append_length]
        have hoi : (indexOnes.apply false (unary C.output.val ++
            encodeFields (fun i => encodeFormula (C.gate i)))).length = C.output.val := by
          rw [first_ones, List.length_replicate]
        have hfe : (unary C.output.val ++ encodeFields (fun i => encodeFormula (C.gate i))).drop
            (C.output.val + 1) = encodeFields (fun i => encodeFormula (C.gate i)) := by
          rw [← unary_length, List.drop_append_length]
        simp only [hqw, Option.isSome_some, ↓reduceIte, wordCircuitParity]
        cases n with
        | zero =>
          have hrec0 : isRec w = false := by simp [isRec, hni]
          simp only [hrec0, Bool.false_eq_true, ↓reduceIte, hni, decide_true, rawParityWitness,
            hqw, dite_eq_left (Nat.zero_le _), circuitWitnessAtWidth]
          unfold circuitParity
          have hsum : (∑ x : Transcript 0, indicator (C.eval x = true) 1) =
              indicator (C.eval (fun i : Fin 0 => false) = true) 1 := by
            rw [Fintype.sum_eq_single (fun i => false) (fun x hx => (hx (funext fun i => i.elim0)).elim)]
          have hev_eq : (fun i : Fin 0 => (fun _ : Fin w.length => false) (i.castLE (Nat.zero_le _))) =
              fun _ => false := funext fun i => i.elim0
          rw [hev_eq, hsum]
          cases C.eval (fun _ => false) <;> simp [indicator]
        | succ k =>
          cases ho_eq : C.output.val with
          | zero =>
            have hrec0 : isRec w = false := by
              dsimp only [isRec]; rw [hqw, hni, hb1e, hgi, hb2e, hoi, ho_eq]; simp
            simp only [hrec0, Bool.false_eq_true, ↓reduceIte, hni]
            have h01 : decide (k + 1 = 0) = false := by simp
            have h10 : decide (k + 1 = 1) = decide (k = 0) := by simp
            rw [h01, h10]
            exact congrArg (fun x => [x]) (parity_zero_output C ho_eq).symm
          | succ o =>
            have hrec1 : isRec w = true := by
              dsimp only [isRec]; rw [hqw, hni, hb1e, hgi, hb2e, hoi, ho_eq]; simp
            have hmk_eq (b : Bool) : mkQ b w = encodeParityCircuit ⟨k, restrictCircuit b C ho_eq⟩ := by
              dsimp only [mkQ]
              rw [hni, hb1e, hgi, hb2e, hoi, hfe, ho_eq, Nat.add_sub_cancel]
              simp only [encodeParityCircuit, encodeCircuit, restrictCircuit, List.append_assoc]
              congr 3
              let fg : ∀ i : Fin C.gateCount, UnboundedFormula (Fin (k + i.val + 1)) :=
                fun i => (C.gate i).renameInputs (fun j => ⟨j.val, by have := j.isLt; omega⟩)
              have hren : encodeFields (fun i => encodeFormula (C.gate i)) =
                  encodeFields (fun i => encodeFormula (fg i)) := by
                apply List.flatMap_congr; intro i _
                exact (encodeFormula_rename_val (n := k + 1 + i.val) (m := k + i.val + 1)
                  (fun j => ⟨j.val, by have := j.isLt; omega⟩) (fun _ => rfl) (C.gate i)).symm
              exact (congrArg (rScan b .tag) hren).trans (rScan_fields b fg)
            simp only [hrec1, ↓reduceIte, qList, List.map_cons, List.map_nil, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, hchar, hmk_eq, wordCircuitParity,
              read_parity_circuit_encode]
            exact congrArg (fun x => [x]) (parity_shannon C ho_eq).symm
    refine ⟨_, hfull.widen ?_, rfl, (congrArg (fun t => t.map M₀.outputAlphabet)
      (BitOraclePrecompose.second_stack c M₀.base.k₁)).trans (out0.trans hHval)⟩
    rw [hfl]
    simp only [totalTime, eval_add, eval_comp, eval_mul, eval_ofNat]
    exact le_rfl
  · intro q hq
    unfold qList at hq
    split at hq
    · rename_i hr
      simp only [isRec, Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨hvs, hnpos⟩, hopos⟩ := hr
      obtain ⟨cq, hqw⟩ := Option.isSome_iff_exists.mp hvs
      obtain ⟨n, C⟩ := cq
      have hew := encode_parity_circuit_of_read hqw
      have hni : (indexOnes.apply false w).length = n := by
        rw [← hew, encodeParityCircuit, first_ones, List.length_replicate]
      have hb1e : w.drop (n + 1) = encodeCircuit C := by
        rw [← hew, encodeParityCircuit, ← unary_length, List.drop_append_length]
      have hgi : (indexOnes.apply false (encodeCircuit C)).length = C.gateCount := by
        rw [encodeCircuit, List.append_assoc, first_ones, List.length_replicate]
      have hb2e : (encodeCircuit C).drop (C.gateCount + 1) =
          unary C.output.val ++ encodeFields (fun i => encodeFormula (C.gate i)) := by
        rw [encodeCircuit, List.append_assoc, ← unary_length, List.drop_append_length]
      have hoi : (indexOnes.apply false (unary C.output.val ++
          encodeFields (fun i => encodeFormula (C.gate i)))).length = C.output.val := by
        rw [first_ones, List.length_replicate]
      have hfe : (unary C.output.val ++ encodeFields (fun i => encodeFormula (C.gate i))).drop
          (C.output.val + 1) = encodeFields (fun i => encodeFormula (C.gate i)) := by
        rw [← unary_length, List.drop_append_length]
      rw [hni] at hnpos
      cases n with
      | zero => omega
      | succ k =>
        have hlt (b : Bool) : (mkQ b w).length < w.length := by
          simp only [hni, hb1e, hgi, hb2e, hoi] at hopos
          cases ho_eq : C.output.val with
          | zero => omega
          | succ o =>
            have hmk_eq : mkQ b w = encodeParityCircuit ⟨k, restrictCircuit b C ho_eq⟩ := by
              dsimp only [mkQ]
              rw [hni, hb1e, hgi, hb2e, hoi, hfe, ho_eq, Nat.add_sub_cancel]
              simp only [encodeParityCircuit, encodeCircuit, restrictCircuit, List.append_assoc]
              congr 3
              let fg : ∀ i : Fin C.gateCount, UnboundedFormula (Fin (k + i.val + 1)) :=
                fun i => (C.gate i).renameInputs (fun j => ⟨j.val, by have := j.isLt; omega⟩)
              have hren : encodeFields (fun i => encodeFormula (C.gate i)) =
                  encodeFields (fun i => encodeFormula (fg i)) := by
                apply List.flatMap_congr; intro i _
                exact (encodeFormula_rename_val (n := k + 1 + i.val) (m := k + i.val + 1)
                  (fun j => ⟨j.val, by have := j.isLt; omega⟩) (fun _ => rfl) (C.gate i)).symm
              exact (congrArg (rScan b .tag) hren).trans (rScan_fields b fg)
            have hflen : (encodeFields (fun i => encodeFormula ((restrictCircuit b C ho_eq).gate i))).length ≤
                (encodeFields (fun i => encodeFormula (C.gate i))).length := by
              simp only [encodeFields, List.length_flatMap, restrictCircuit]
              apply List.sum_le_sum; intro i _
              exact (restrictFormula_len b _).trans_eq
                (congrArg List.length (encodeFormula_rename_val
                  (fun j : Fin (k + 1 + i.val) => (⟨j.val, by have := j.isLt; omega⟩ : Fin (k + i.val + 1)))
                  (fun _ => rfl) (C.gate i)))
            rw [hmk_eq, ← hew]
            simp only [encodeParityCircuit, encodeCircuit, restrictCircuit, List.length_append,
              unary_length, ho_eq] at hflen ⊢
            omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨(hlt false).le, hlt false⟩
        · exact ⟨(hlt true).le, hlt true⟩
    · cases hq

end SelfReducibility

end NPOracle.H2Lowness
