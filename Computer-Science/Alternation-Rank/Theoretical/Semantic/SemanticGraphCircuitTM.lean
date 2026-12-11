import Theoretical.Semantic.SemanticGraphModel
import Theoretical.Machines.Circuits.RawCircuitTM
import Theoretical.Machines.BitOracle.BitMachineClean
import Theoretical.Machines.BitOracle.BitEmit
import Theoretical.Machines.BitOracle.BitWriter
import Theoretical.Machines.BitOracle.BitWriterIndex
import Theoretical.Machines.BitOracle.BitWriterLoop
import Theoretical.Machines.BitOracle.BitWriterIterate
import Theoretical.Machines.BitOracle.BitPredicates
import Theoretical.Machines.BitOracle.BitChecks
import Theoretical.Machines.BitOracle.BitDigits
import Theoretical.Machines.BitOracle.BitPowers
import Theoretical.Machines.BitOracle.BitBlockRows
import Theoretical.Hierarchy.Toda.TodaUniform
import Theoretical.Machines.SAT.RawSATBatch
import Theoretical.Machines.SAT.RawSATFrameEncoding
import Theoretical.Rank.ActualRankEncoding
import Theoretical.Machines.Core.ThresholdEncoding
import Theoretical.Rank.EncodingConsumption
import Theoretical.Machines.SAT.SATWitnessWire

/-! Total polynomial-time evaluator for `ActualRankEncoding` circuits (via
`RawCircuitTM` + `BitMachineClean`) and reusable `BitEmit` parsing/encoding
combinators for `RawSystem`, `Signs`, framed word batches, and binary `Nat`. -/

namespace NPOracle.SemanticGraph

open Turing StateTransition Polynomial
open ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate
open CertificateVerifier BitEmit TodaExistential.Timed AdaptiveSATBlocks

/-! ### 1. Exact-end total circuit evaluator via `RawCircuitTM` -/

namespace EvalCircuitTM

inductive Label where
  | core (l : RawCircuitTM.Label)
  | finish
  deriving DecidableEq, Fintype

abbrev Stack := RawCircuitTM.Stack
abbrev Alphabet := RawCircuitTM.Alphabet
abbrev Register := RawCircuitTM.Register
abbrev Code := TM2.Stmt Alphabet Label Register

def lift : RawCircuitTM.Code → Code
  | .push k f q => .push k f (lift q)
  | .peek k f q => .peek k f (lift q)
  | .pop k f q => .pop k f (lift q)
  | .load f q => .load f (lift q)
  | .branch f a b => .branch f (lift a) (lift b)
  | .goto f => .goto fun r => .core (f r)
  | .halt => .goto fun _ => .finish

def instructions : Label → Code
  | .core l => lift (RawCircuitTM.instructions l)
  | .finish =>
    .peek (.compiler .source) (fun r b => { r with present := b.isSome })
      (.branch (fun r => r.present)
        (.pop .results (fun r _ => r) .halt)
        .halt)

def machine : FinTM2 where
  K := Stack
  k₀ := .compiler .source
  k₁ := .results
  Γ := Alphabet
  Λ := Label
  main := .core .inputWidth
  σ := Register
  initialState := RawCircuitTM.clear
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

abbrev Cfg := machine.Cfg

def embed (c : RawCircuitTM.Cfg) : Cfg :=
  ⟨some (c.l.elim .finish Label.core), c.var, c.stk⟩

private theorem lift_aux (q : RawCircuitTM.Code) (r : Register) (stk : ∀ k, List (Alphabet k)) :
    TM2.stepAux (lift q) r stk = embed (TM2.stepAux q r stk) := by
  induction q generalizing r stk with
  | push _ _ _ ih => exact ih _ _
  | peek _ _ _ ih => exact ih _ _
  | pop _ _ _ ih => exact ih _ _
  | load _ _ ih => exact ih _ _
  | branch f a b ha hb => cases hf : f r <;> simp [lift, TM2.stepAux, hf, ha, hb] <;> rfl
  | goto => rfl
  | halt => rfl

private theorem embed_step {a b : RawCircuitTM.Cfg} (h : RawCircuitTM.machine.step a = some b) :
    machine.step (embed a) = some (embed b) := by
  rcases a with ⟨l, r, stk⟩
  cases l with
  | none => cases h
  | some l =>
    cases h
    exact congrArg some (lift_aux (RawCircuitTM.instructions l) r stk)

private def ready (l : RawCircuitTM.Label) (s : FormulaCompilerTM.Stacks) (wires : List Bool) :
    RawCircuitTM.Cfg :=
  ⟨some l, RawCircuitTM.clear, fun k => match k with
    | .compiler j => (FormulaCompilerTM.config none FormulaCompilerTM.clear s).stk j
    | .wires => wires
    | .results | .displaced => []⟩

private theorem raw_trans {a b c : RawCircuitTM.Cfg} {p q : Nat}
    (h1 : Nonempty (EvalsToInTime RawCircuitTM.machine.step a (some b) p))
    (h2 : Nonempty (EvalsToInTime RawCircuitTM.machine.step b (some c) q)) :
    Nonempty (EvalsToInTime RawCircuitTM.machine.step a (some c) (p + q)) := by
  obtain ⟨h1⟩ := h1; obtain ⟨h2⟩ := h2
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans RawCircuitTM.machine.step p q a b (some c) h1 h2⟩

private theorem raw_one {a b : RawCircuitTM.Cfg} (h : RawCircuitTM.machine.step a = some b) :
    Nonempty (EvalsToInTime RawCircuitTM.machine.step a (some b) 1) :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

local macro "raw_step" : tactic =>
  `(tactic| simp [RawCircuitTM.machine, ready, RawCircuitTM.instructions, RawCircuitTM.jump,
      RawCircuitTM.readBit, RawCircuitTM.loadInputBit, RawCircuitTM.clear,
      FormulaCompilerTM.config, FinTM2.step, TM2.step, TM2.stepAux, Function.update] <;>
    congr <;> funext k <;> cases k with | compiler j => cases j <;> rfl | wires | results | displaced => rfl)

private theorem width_none (k : Nat) (s : FormulaCompilerTM.Stacks) :
    ∃ c : RawCircuitTM.Cfg, c.l = none ∧ c.stk .results = [] ∧
      Nonempty (EvalsToInTime RawCircuitTM.machine.step
        (ready .inputWidth { s with source := List.replicate k true } []) (some c) (k + 1)) := by
  induction k generalizing s with
  | zero =>
    let d := TM2.stepAux (RawCircuitTM.instructions .inputWidth) RawCircuitTM.clear
      (ready .inputWidth { s with source := [] } []).stk
    exact ⟨d, rfl, rfl, ⟨⟨⟨1, rfl⟩, le_rfl⟩⟩⟩
  | succ k ih =>
    have hstep : RawCircuitTM.machine.step
        (ready .inputWidth { s with source := true :: List.replicate k true } []) =
        some (ready .inputWidth { s with source := List.replicate k true, width := () :: s.width } []) := by
      raw_step
    obtain ⟨c, hl, hr, run⟩ := ih { s with width := () :: s.width }
    obtain ⟨h12⟩ := raw_trans (raw_one hstep) run
    refine ⟨c, hl, hr, ⟨?_⟩⟩
    rw [List.replicate_succ]
    exact ⟨h12.toEvalsTo, h12.steps_le_m.trans (by omega)⟩

private theorem width_ok (k : Nat) (s : FormulaCompilerTM.Stacks) :
    Nonempty (EvalsToInTime RawCircuitTM.machine.step
      (ready .inputWidth { s with source := unary k ++ s.source } [])
      (some (ready .inputBits { s with width := List.replicate k () ++ s.width } [])) (k + 1)) := by
  induction k generalizing s with
  | zero =>
    have hstep : RawCircuitTM.machine.step
        (ready .inputWidth { s with source := false :: s.source } []) =
        some (ready .inputBits s []) := by raw_step
    exact ⟨⟨⟨1, hstep⟩, le_rfl⟩⟩
  | succ k ih =>
    have hstep : RawCircuitTM.machine.step
        (ready .inputWidth { s with source := true :: (unary k ++ s.source) } []) =
        some (ready .inputWidth { s with source := unary k ++ s.source, width := () :: s.width } []) := by
      raw_step
    have run := ih { s with width := () :: s.width }
    have hrep : List.replicate k () ++ () :: s.width = List.replicate (k + 1) () ++ s.width := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep] at run
    obtain ⟨h12⟩ := raw_trans (raw_one hstep) run
    simp only [unary, List.replicate_succ, List.cons_append]
    exact ⟨⟨h12.toEvalsTo, h12.steps_le_m.trans (by omega)⟩⟩

private theorem bits_short (rest : List Bool) (extra : Nat) (s : FormulaCompilerTM.Stacks)
    (wires : List Bool) :
    ∃ c : RawCircuitTM.Cfg, c.l = none ∧ c.stk .results = [] ∧
      Nonempty (EvalsToInTime RawCircuitTM.machine.step
        (ready .inputBits { s with source := rest, width := List.replicate (rest.length + (extra + 1)) () } wires)
        (some c) (rest.length + 1)) := by
  induction rest generalizing s wires with
  | nil =>
    let s0 : FormulaCompilerTM.Stacks :=
      { s with source := [], width := List.replicate (([] : List Bool).length + (extra + 1)) () }
    have hs : s0.width = () :: List.replicate extra () := by simp [s0, List.replicate_succ]
    let d := TM2.stepAux (RawCircuitTM.instructions .inputBits) RawCircuitTM.clear
      (ready .inputBits s0 wires).stk
    have hd : d.l = none ∧ d.stk .results = [] := by
      simp [d, RawCircuitTM.instructions, ready, FormulaCompilerTM.config, s0,
        TM2.stepAux, RawCircuitTM.readBit, RawCircuitTM.clear, Function.update,
        List.replicate_succ]; rfl
    exact ⟨d, hd.1, hd.2, raw_one (b := d) rfl⟩
  | cons b rest ih =>
    have hlen : (b :: rest).length + (extra + 1) = (rest.length + (extra + 1)) + 1 := by simp; omega
    let s1 : FormulaCompilerTM.Stacks :=
      { s with source := b :: rest, width := () :: List.replicate (rest.length + (extra + 1)) () }
    let s2 : FormulaCompilerTM.Stacks :=
      { s with source := rest, width := List.replicate (rest.length + (extra + 1)) (), scratch := () :: s.scratch }
    have hstep : RawCircuitTM.machine.step (ready .inputBits s1 wires) =
        some (ready .inputBits s2 (b :: wires)) := by
      dsimp only [s1, s2]; cases b <;> raw_step
    obtain ⟨c, hl, hr, run⟩ := ih { s with scratch := () :: s.scratch } (b :: wires)
    obtain ⟨h12⟩ := raw_trans (raw_one hstep) run
    refine ⟨c, hl, hr, ⟨?_⟩⟩
    rw [hlen, List.replicate_succ]
    exact ⟨h12.toEvalsTo, h12.steps_le_m.trans (by simp; omega)⟩

theorem readUnary_none_eq (bits : List Bool) (h : readUnary bits = none) :
    bits = List.replicate bits.length true := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    cases b
    · cases h
    · simp only [readUnary, Option.map_eq_none_iff] at h
      rw [List.length_cons, List.replicate_succ, ← ih h]

private theorem init_eq (bits : List Bool) :
    initList RawCircuitTM.machine bits = ready .inputWidth { source := bits } [] := by
  unfold initList ready
  congr 1; funext k
  cases k with | compiler j => cases j <;> rfl | _ => rfl

def spec (bits : List Bool) : List Bool :=
  match readUnary bits with
  | none => []
  | some (n, rest) =>
    if hn : n ≤ rest.length then
      match readCircuit n (rest.drop n) with
      | some (C, []) => [C.eval fun i => (rest.take n).get ⟨i.val, by simp [hn]⟩]
      | _ => []
    else []

private theorem core_total (bits : List Bool) :
    ∃ c : RawCircuitTM.Cfg, c.l = none ∧
      Nonempty (EvalsToInTime RawCircuitTM.machine.step (initList RawCircuitTM.machine bits)
        (some c) (32 * (bits.length + 1) ^ 2)) ∧
      ((c.stk (.compiler .source) = [] → c.stk .results = spec bits) ∧
       (c.stk (.compiler .source) ≠ [] → spec bits = [] ∧ (c.stk .results).tail = [])) := by
  cases hu : readUnary bits with
  | none =>
    obtain ⟨c, hl, hr, ⟨run⟩⟩ := width_none bits.length {}
    rw [← readUnary_none_eq bits hu] at run
    rw [← init_eq] at run
    refine ⟨c, hl, ⟨⟨run.toEvalsTo, run.steps_le_m.trans (by nlinarith)⟩⟩, ?_⟩
    exact ⟨fun _ => hr.trans (by simp [spec, hu]; rfl), fun _ => ⟨by simp [spec, hu], by simp [hr]⟩⟩
  | some p =>
    obtain ⟨n, rest⟩ := p
    have hpre := readUnary_prefix hu
    have hlen : bits.length = n + 1 + rest.length := by
      rw [hpre, List.length_append, unary_length]
    by_cases hn : n ≤ rest.length
    · let x : Transcript n := fun i => (rest.take n).get ⟨i.val, by simp [hn]⟩
      have hx : List.ofFn x = rest.take n := by
        apply List.ext_getElem <;> simp [x, hn]
      have hin : bits = RawCircuitTM.input x (rest.drop n) := by
        rw [hpre, RawCircuitTM.input, hx, List.append_assoc, List.take_append_drop]
      cases hc : readCircuit n (rest.drop n) with
      | none =>
        obtain ⟨c, hl, hr, ⟨run⟩⟩ := RawCircuitTM.reject_malformed_body hc x
        rw [← hin] at run
        refine ⟨c, hl, ⟨⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩⟩, ?_⟩
        · unfold FormulaCompilerTM.circuitParseBudget
          have hdrop : (rest.drop n).length ≤ bits.length := by simp; omega
          have hnle : n ≤ bits.length := by omega
          nlinarith
        · exact ⟨fun _ => hr.trans (by simp [spec, hu, hn, hc]; rfl),
            fun _ => ⟨by simp [spec, hu, hn, hc], by simp [hr]⟩⟩
      | some pair =>
        obtain ⟨C, suffix⟩ := pair
        obtain ⟨⟨run⟩, _⟩ := RawCircuitTM.decode_and_evaluate_quadratic hc x
        rw [← hin] at run
        refine ⟨RawCircuitTM.result suffix (C.eval x), rfl, ⟨run⟩, ?_⟩
        cases suffix with
        | nil =>
          exact ⟨fun _ => by change [C.eval x] = spec bits; simp [spec, hu, hn, hc, x],
            fun h => False.elim (h rfl)⟩
        | cons b bs =>
          exact ⟨fun h => False.elim (List.cons_ne_nil b bs h),
            fun _ => ⟨by simp [spec, hu, hn, hc], rfl⟩⟩
    · have hex : n = rest.length + ((n - rest.length - 1) + 1) := by omega
      have r1 := width_ok n { source := rest }
      obtain ⟨c, hl, hr, r2⟩ := bits_short rest (n - rest.length - 1) { source := rest } []
      dsimp only at r1
      rw [List.append_nil] at r1
      rw [← hex] at r2
      obtain ⟨r12⟩ := raw_trans r1 r2
      rw [← hpre, ← init_eq] at r12
      refine ⟨c, hl, ⟨⟨r12.toEvalsTo, r12.steps_le_m.trans (by nlinarith)⟩⟩, ?_⟩
      exact ⟨fun _ => hr.trans (by simp [spec, hu, hn]; rfl),
        fun _ => ⟨by simp [spec, hu, hn], by simp [hr]⟩⟩

noncomputable def rawClock : Polynomial Nat := C 32 * (X + 1) ^ 2 + 1

private theorem wrap_total (bits : List Bool) :
    ∃ d : Cfg, d.l = none ∧ d.stk .results = spec bits ∧
      Nonempty (EvalsToInTime machine.step (initList machine bits) (some d)
        (rawClock.eval bits.length)) := by
  obtain ⟨c, hl, ⟨run⟩, hspec⟩ := core_total bits
  obtain ⟨lifted⟩ := map_timed_run embed (fun _ _ => embed_step) ⟨run⟩
  have hinit : embed (initList RawCircuitTM.machine bits) = initList machine bits := rfl
  rw [hinit] at lifted
  have hemb : embed c = ⟨some .finish, c.var, c.stk⟩ := by
    rcases c with ⟨lc, vc, sc⟩; cases hl; rfl
  rw [hemb] at lifted
  let d := TM2.stepAux (instructions .finish) c.var c.stk
  have hfin : machine.step ⟨some .finish, c.var, c.stk⟩ = some d := rfl
  have hfull := EvalsToInTime.trans machine.step (32 * (bits.length + 1) ^ 2) 1
    (initList machine bits) ⟨some .finish, c.var, c.stk⟩ (some d) lifted ⟨⟨1, hfin⟩, le_rfl⟩
  have hclk : rawClock.eval bits.length = 1 + 32 * (bits.length + 1) ^ 2 := by
    simp [rawClock]; omega
  refine ⟨d, ?_, ?_, ⟨by simpa [hclk] using hfull⟩⟩
  · cases hsrc : c.stk (.compiler .source) <;>
      simp [d, instructions, TM2.stepAux, hsrc] <;> rfl
  · cases hsrc : c.stk (.compiler .source) with
    | nil =>
      simp only [d, instructions, TM2.stepAux, hsrc]
      exact hspec.1 hsrc
    | cons b bs =>
      obtain ⟨hs, ht⟩ := hspec.2 (by simp [hsrc])
      have hds : d.stk .results = (c.stk .results).tail := by
        dsimp only [d, instructions, TM2.stepAux]
        rw [hsrc]
        change (Function.update (c.stk : (k : RawCircuitTM.Stack) → List (Alphabet k)) .results
          (c.stk .results).tail) .results = (c.stk .results).tail
        exact Function.update_self _ _ _
      rw [hds, hs, ht]; rfl

noncomputable def generator : Generator where
  machine := BitMachineClean.machine machine (BitMachineClean.workSlots machine)
  inputBool := rfl
  outputBool := rfl
  generate := spec
  clock := BitMachineClean.clock machine rawClock
  runs bits := by
    obtain ⟨d, hl, hout, hrun⟩ := wrap_total bits
    have hc := BitMachineClean.clean_clock machine bits d (rawClock.eval bits.length) hrun hl
    have hs : d.stk machine.k₁ = spec bits := hout
    rw [hs] at hc
    have hclk' : (BitMachineClean.clock machine rawClock).eval bits.length =
        rawClock.eval bits.length + (BitMachineClean.workSlots machine).length *
          (bits.length + rawClock.eval bits.length * StackRunSize.machineBound machine + 1) + 3 := by
      simp [BitMachineClean.clock]
    exact hclk'.symm ▸ hc

theorem spec_input {n : Nat} (x : Transcript n) (code : List Bool) :
    spec (unary n ++ List.ofFn x ++ code) =
      match readCircuit n code with
      | some (C, []) => [C.eval x]
      | _ => [] := by
  unfold spec
  rw [List.append_assoc, readUnary_encode]
  dsimp only
  have hle : n ≤ (List.ofFn x ++ code).length := by simp
  rw [dite_eq_left hle, List.drop_left' List.length_ofFn]
  cases readCircuit n code with
  | none => rfl
  | some p =>
    obtain ⟨C, suf⟩ := p
    cases suf with
    | cons _ _ => rfl
    | nil =>
      dsimp only; congr 1; congr 1; funext i; simp

end EvalCircuitTM

theorem evalCircuit_computes : Computes EvalCircuitTM.spec :=
  ⟨EvalCircuitTM.generator, rfl⟩

/-! ### 2. Encoding/decoding round-trips and structural helpers -/

theorem encodeCircuit_cast {m n : Nat} (h : m = n) (C : BooleanCircuit m) :
    encodeCircuit (cast (congrArg BooleanCircuit h) C) = encodeCircuit C := by
  subst h; rfl

theorem eval_cast_circuit {m n : Nat} (h : m = n) (C : BooleanCircuit m) (x : Transcript n) :
    (cast (congrArg BooleanCircuit h) C).eval x = C.eval (fun i => x (i.cast h)) := by
  subst h; rfl

theorem list_ofFn_finAppend {m n : Nat} (a : Transcript m) (b : Transcript n) :
    List.ofFn (Fin.append a b) = List.ofFn a ++ List.ofFn b := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    by_cases hi : i < m
    · rw [List.getElem_append_left (by simp [hi])]
      simp [Fin.append, Fin.addCases, hi]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [Fin.append, Fin.addCases, hi]

theorem frame_eq_iff {a₁ b₁ a₂ b₂ : List Bool} (h : frame a₁ b₁ = frame a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hu := congrArg readUnary h
  simp only [frame, List.append_assoc, readUnary_encode, Option.some.injEq, Prod.mk.injEq] at hu
  obtain ⟨hlen, hrest⟩ := hu
  have ha : a₁ = a₂ := by
    have ht := congrArg (List.take a₁.length) hrest
    simpa [hlen] using ht
  subst ha
  exact ⟨rfl, List.append_cancel_left hrest⟩

theorem readCircuit_exact_eq {n : Nat} {code : List Bool} {C : BooleanCircuit n}
    (h : readCircuit n code = some (C, [])) : code = encodeCircuit C := by
  simpa using ActualRankEncoding.readCircuit_prefix h

theorem rawSystem_decode_encode (F : RawSystem) : RawSystem.decode F.encode = some F := by
  have hdec : ∀ (base w k : Nat) (f : (i : Fin k) → BooleanCircuit (base + i.val + w)),
      RawSystem.decodeCircuits base w k (List.ofFn fun i => encodeCircuit (f i)) = some f := by
    intro base w k
    induction k generalizing base with
    | zero =>
      intro f
      simp only [List.ofFn_zero, RawSystem.decodeCircuits, Option.some.injEq]
      funext i; exact i.elim0
    | succ k ih =>
      intro f
      rw [List.ofFn_succ, RawSystem.decodeCircuits]
      have hrc := readCircuit_encode (f 0) []
      rw [List.append_nil] at hrc
      let f' : (i : Fin k) → BooleanCircuit (base + 1 + i.val + w) :=
        fun i => cast (congrArg BooleanCircuit (by simp; omega)) (f i.succ)
      have hcode : (fun i : Fin k => encodeCircuit (f i.succ)) =
          fun i : Fin k => encodeCircuit (f' i) := by
        funext i; exact (encodeCircuit_cast (by simp; omega : base + i.succ.val + w = base + 1 + i.val + w) (f i.succ)).symm
      change ((readCircuit (base + 0 + w) (encodeCircuit (f 0))).bind fun p =>
        if p.2.isEmpty then (RawSystem.decodeCircuits (base + 1) w k (List.ofFn fun i : Fin k => encodeCircuit (f i.succ))).bind
          fun tl => some (fun i => Fin.cases (motive := fun j : Fin (k + 1) => BooleanCircuit (base + j.val + w)) p.1
            (fun j => cast (by congr 1; simp; omega) (tl j)) i)
        else none) = some f
      have hrc0 : readCircuit (base + 0 + w) (encodeCircuit (f 0)) = some (f 0, []) := hrc
      rw [hrc0]
      simp only [Option.bind_some, hcode, ih (base + 1) f']
      apply congrArg some
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      apply eq_of_heq
      dsimp [f']
      exact (cast_heq (congrArg BooleanCircuit (by simp; omega)) _).trans
        (cast_heq (congrArg BooleanCircuit (by simp; omega)) _)
  unfold RawSystem.decode RawSystem.encode
  rw [List.append_assoc, readUnary_encode]
  simp only [bind, Option.bind_some, readUnary_encode, RawSATBatch.read_frame_words]
  let f : (i : Fin F.q) → BooleanCircuit (0 + i.val + F.witnessBits) :=
    fun i => cast (congrArg BooleanCircuit (by omega)) (F.verify i)
  have hcode : (fun i : Fin F.q => encodeCircuit (F.verify i)) =
      fun i : Fin F.q => encodeCircuit (f i) := by
    funext i; exact (encodeCircuit_cast (by omega : i.val + F.witnessBits = 0 + i.val + F.witnessBits) (F.verify i)).symm
  rw [hcode, hdec 0 F.witnessBits F.q f, Option.bind_some, Option.pure_def, Option.some.injEq]
  cases F with
  | mk q w verify =>
    dsimp only at *
    congr 1; funext i
    apply eq_of_heq; dsimp [f]
    exact (cast_heq _ _).trans (cast_heq _ _)

theorem rawSystem_decode_exact {bits : List Bool} {F : RawSystem}
    (h : RawSystem.decode bits = some F) : bits = F.encode := by
  have hdec : ∀ (base w k : Nat) (ws : List (List Bool))
      (f : (i : Fin k) → BooleanCircuit (base + i.val + w)),
      RawSystem.decodeCircuits base w k ws = some f →
      ws = List.ofFn fun i => encodeCircuit (f i) := by
    intro base w k
    induction k generalizing base with
    | zero => intro ws f hf; cases ws with | nil => simp | cons _ _ => simp [RawSystem.decodeCircuits] at hf
    | succ k ih =>
      intro ws f hf
      cases ws with
      | nil => simp [RawSystem.decodeCircuits] at hf
      | cons c cs =>
        simp only [RawSystem.decodeCircuits, bind] at hf
        cases hr : readCircuit (base + 0 + w) c with
        | none => rw [hr] at hf; cases hf
        | some pair =>
          obtain ⟨hd, tail⟩ := pair
          rw [hr, Option.bind_some] at hf
          cases tail with
          | cons _ _ => simp at hf
          | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte] at hf
            cases htl : RawSystem.decodeCircuits (base + 1) w k cs with
            | none => rw [htl] at hf; cases hf
            | some tl =>
              rw [htl, Option.bind_some, Option.pure_def, Option.some.injEq] at hf
              subst hf
              rw [readCircuit_exact_eq hr, ih (base + 1) cs tl htl, List.ofFn_succ]
              congr 1
              apply congrArg List.ofFn; funext j
              exact (encodeCircuit_cast (by simp; omega : base + 1 + j.val + w = base + j.succ.val + w) (tl j)).symm
  unfold RawSystem.decode at h
  simp only [bind] at h
  cases hq : readUnary bits with
  | none => rw [hq] at h; cases h
  | some p1 =>
    obtain ⟨q, r1⟩ := p1
    rw [hq, Option.bind_some] at h
    cases hw : readUnary r1 with
    | none => rw [hw] at h; cases h
    | some p2 =>
      obtain ⟨w, r2⟩ := p2
      rw [hw, Option.bind_some] at h
      cases hws : readFrameWords r2 with
      | none => rw [hws] at h; cases h
      | some ws =>
        rw [hws, Option.bind_some] at h
        cases hcs : RawSystem.decodeCircuits 0 w q ws with
        | none => rw [hcs] at h; cases h
        | some cs =>
          rw [hcs, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst h
          rw [readUnary_prefix hq, readUnary_prefix hw, RawSATBatch.read_frame_exact hws,
            hdec 0 w q ws cs hcs]
          unfold RawSystem.encode
          rw [List.append_assoc]
          congr 2; congr 1; apply congrArg List.ofFn; funext i
          exact (encodeCircuit_cast (by omega : 0 + i.val + w = i.val + w) (cs i)).symm

theorem decodeCircuits_iff {base w k : Nat} {ws : List (List Bool)} :
    (RawSystem.decodeCircuits base w k ws).isSome ↔
      ws.length = k ∧ ∀ i : Fin k, ∃ C, readCircuit (base + i.val + w) (ws[i.val]?.getD []) = some (C, []) := by
  induction k generalizing base ws with
  | zero => cases ws <;> simp [RawSystem.decodeCircuits]
  | succ k ih =>
    cases ws with
    | nil => simp [RawSystem.decodeCircuits]
    | cons c cs =>
      simp only [RawSystem.decodeCircuits, bind, List.length_cons, Nat.succ.injEq]
      cases hr : readCircuit (base + 0 + w) c with
      | none =>
        simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
        rintro ⟨_, hall⟩; obtain ⟨C, hC⟩ := hall 0
        have hr' : readCircuit (base + 0 + w) c = some (C, []) := hC
        rw [hr] at hr'; cases hr'
      | some pair =>
        obtain ⟨hd, tail⟩ := pair
        rw [Option.bind_some]
        cases tail with
        | cons _ _ =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff]
          rintro ⟨_, hall⟩; obtain ⟨C, hC⟩ := hall 0
          have hr' : readCircuit (base + 0 + w) c = some (C, []) := hC
          rw [hr] at hr'; cases hr'
        | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte, Option.pure_def]
          have hbind : ((RawSystem.decodeCircuits (base + 1) w k cs).bind
              (fun tl => some (fun i : Fin (k + 1) =>
                Fin.cases (motive := fun j : Fin (k + 1) => BooleanCircuit (base + j.val + w)) hd
                  (fun j => cast (by congr 1; simp; omega) (tl j)) i))).isSome =
              (RawSystem.decodeCircuits (base + 1) w k cs).isSome := by
            cases RawSystem.decodeCircuits (base + 1) w k cs <;> rfl
          rw [hbind, ih]
          constructor
          · rintro ⟨hlen, hall⟩
            refine ⟨hlen, fun i => Fin.cases ⟨hd, by simpa using hr⟩ (fun j => ?_) i⟩
            obtain ⟨C, hC⟩ := hall j
            have heq : base + 1 + j.val + w = base + j.succ.val + w := by simp; omega
            have hC' : readCircuit (base + j.succ.val + w) (cs[j.val]?.getD []) =
                some (cast (congrArg BooleanCircuit heq) C, []) := by
              generalize h : base + j.succ.val + w = m at heq ⊢; subst heq; exact hC
            exact ⟨cast (congrArg BooleanCircuit heq) C, hC'⟩
          · rintro ⟨hlen, hall⟩
            refine ⟨hlen, fun j => ?_⟩
            obtain ⟨C, hC⟩ := hall j.succ
            have heq : base + j.succ.val + w = base + 1 + j.val + w := by simp; omega
            have hC' : readCircuit (base + 1 + j.val + w) (cs[j.val]?.getD []) =
                some (cast (congrArg BooleanCircuit heq) C, []) := by
              generalize h : base + 1 + j.val + w = m at heq ⊢; subst heq; exact hC
            exact ⟨cast (congrArg BooleanCircuit heq) C, hC'⟩

theorem decodeSignQuery_encode (F : RawSystem) (i : Fin F.q) (j : Fin i.val) :
    decodeSignQuery (encodeSignQuery F i.val j.val) = some ⟨F, i, j⟩ := by
  unfold decodeSignQuery encodeSignQuery frame
  rw [List.append_assoc, readUnary_encode]
  simp only [bind, Option.bind_some, List.length_append, Nat.le_add_right, ↓reduceIte,
    List.take_left, List.drop_left, rawSystem_decode_encode, readUnary_encode,
    show readUnary (unary j.val) = some (j.val, []) from by simpa using readUnary_encode j.val [],
    List.isEmpty_nil, i.isLt, j.isLt, dite_true]

theorem decodeGraphInstance_encode (F : RawSystem) (G : Signs F.q) :
    decodeGraphInstance (encodeGraphInstance F G) = some ⟨F, G⟩ := by
  unfold decodeGraphInstance encodeGraphInstance frame
  rw [List.append_assoc, readUnary_encode]
  have hrs : ThresholdEncoding.readSigns F.q (encodeSigns G) = G := by
    simpa using readSigns_encode G []
  simp [rawSystem_decode_encode, hrs]

theorem decodeGraphInstance_spec {bits : List Bool} {F : RawSystem} {G : Signs F.q}
    (h : decodeGraphInstance bits = some ⟨F, G⟩) :
    ∃ gBits : List Bool, bits = frame F.encode gBits ∧
      gBits.length = 2 * (F.q * F.q) ∧ G = ThresholdEncoding.readSigns F.q gBits := by
  unfold decodeGraphInstance at h
  simp only [bind] at h
  cases hu : readUnary bits with
  | none => rw [hu] at h; cases h
  | some p =>
    obtain ⟨len, r0⟩ := p
    rw [hu, Option.bind_some] at h
    split_ifs at h with hle
    · cases hF : RawSystem.decode (r0.take len) with
      | none => rw [hF] at h; cases h
      | some F' =>
        rw [hF, Option.bind_some] at h
        split_ifs at h with hglen
        · simp only [Option.some.injEq, Sigma.mk.inj_iff] at h
          obtain ⟨rfl, hG⟩ := h
          have hG' := eq_of_heq hG
          have hFeq := rawSystem_decode_exact hF
          have hlen_eq : len = F'.encode.length := by
            rw [← hFeq, List.length_take, min_eq_left hle]
          refine ⟨r0.drop len, ?_, hglen, hG'.symm⟩
          rw [readUnary_prefix hu, frame, List.append_assoc, ← hlen_eq, ← hFeq, List.take_append_drop]

theorem decodeMinCertQuery_encode (F : RawSystem) (K : Nat) :
    decodeMinCertQuery (encodeMinCertQuery F K) = some (F, K) := by
  unfold decodeMinCertQuery encodeMinCertQuery frame
  rw [List.append_assoc, readUnary_encode]
  simp only [bind, Option.bind_some, List.length_append, Nat.le_add_right, ↓reduceIte,
    List.take_left, List.drop_left, rawSystem_decode_encode, readNat_encode]

theorem decodeCompletionQuery_encode (F : RawSystem) (G : Signs F.q) (i : Fin F.q) (p : History i) :
    decodeCompletionQuery (encodeCompletionQuery F G i p) = some ⟨F, G, i, p⟩ := by
  unfold decodeCompletionQuery encodeCompletionQuery frame
  rw [List.append_assoc, readUnary_encode]
  simp only [bind, Option.bind_some, List.length_append, Nat.le_add_right, ↓reduceIte,
    List.take_left, List.drop_left, decodeGraphInstance_encode, readUnary_encode, i.isLt,
    List.length_ofFn, dite_true, Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  funext j; simp

theorem transformer_decode_encode {q w : Nat} {i : Fin q} (T : WitnessTransformer q w i) :
    WitnessTransformer.decode q w i T.encode = some T := by
  have hdec : ∀ (arity k : Nat) (f : Fin k → BooleanCircuit arity),
      WitnessTransformer.decodeBits arity k (List.ofFn fun b => encodeCircuit (f b)) = some f := by
    intro arity k
    induction k with
    | zero =>
      intro f; simp only [List.ofFn_zero, WitnessTransformer.decodeBits, Option.some.injEq]
      funext b; exact b.elim0
    | succ k ih =>
      intro f
      rw [List.ofFn_succ, WitnessTransformer.decodeBits]
      have hrc := readCircuit_encode (f 0) []
      rw [List.append_nil] at hrc
      simp only [hrc, bind, Option.bind_some, List.isEmpty_nil, ↓reduceIte,
        ih (fun b => f b.succ), Option.pure_def, Option.some.injEq]
      exact Fin.cons_self_tail f
  unfold WitnessTransformer.decode WitnessTransformer.encode
  simp [RawSATBatch.read_frame_words, hdec]

theorem decodeBits_iff {arity k : Nat} {ws : List (List Bool)} :
    (WitnessTransformer.decodeBits arity k ws).isSome ↔
      ws.length = k ∧ ∀ b : Fin k, ∃ C, readCircuit arity (ws[b.val]?.getD []) = some (C, []) := by
  induction k generalizing ws with
  | zero => cases ws <;> simp [WitnessTransformer.decodeBits]
  | succ k ih =>
    cases ws with
    | nil => simp [WitnessTransformer.decodeBits]
    | cons c cs =>
      simp only [WitnessTransformer.decodeBits, bind, List.length_cons, Nat.succ.injEq]
      cases hr : readCircuit arity c with
      | none =>
        simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
        rintro ⟨_, hall⟩; obtain ⟨C, hC⟩ := hall 0
        have hr' : readCircuit arity c = some (C, []) := hC
        rw [hr] at hr'; cases hr'
      | some pair =>
        obtain ⟨hd, tail⟩ := pair
        rw [Option.bind_some]
        cases tail with
        | cons _ _ =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff]
          rintro ⟨_, hall⟩; obtain ⟨C, hC⟩ := hall 0
          have hr' : readCircuit arity c = some (C, []) := hC
          rw [hr] at hr'; cases hr'
        | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte, Option.pure_def]
          have hbind : ((WitnessTransformer.decodeBits arity k cs).bind
              (fun tl => some (Fin.cons (α := fun _ => BooleanCircuit arity) hd tl))).isSome =
              (WitnessTransformer.decodeBits arity k cs).isSome := by
            cases WitnessTransformer.decodeBits arity k cs <;> rfl
          rw [hbind, ih]
          constructor
          · rintro ⟨hlen, hall⟩
            exact ⟨hlen, fun b => Fin.cases ⟨hd, by simpa using hr⟩ hall b⟩
          · rintro ⟨hlen, hall⟩
            exact ⟨hlen, fun b => hall b.succ⟩

theorem decodeTransformerQuery_encode (F : RawSystem) (G : Signs F.q) (i : Fin F.q)
    (T : WitnessTransformer F.q F.witnessBits i) :
    decodeTransformerQuery (encodeTransformerQuery F G i T) = some ⟨F, G, i, T⟩ := by
  unfold decodeTransformerQuery encodeTransformerQuery frame
  rw [List.append_assoc, readUnary_encode]
  simp [decodeGraphInstance_encode, i.isLt, transformer_decode_encode]

theorem rawSystem_q_le_len (F : RawSystem) : F.q ≤ F.encode.length := by
  simp only [RawSystem.encode, List.length_append, unary_length]; omega

theorem rawSystem_w_le_len (F : RawSystem) : F.witnessBits ≤ F.encode.length := by
  simp only [RawSystem.encode, List.length_append, unary_length]; omega

theorem readUnary_eq_indexOnes (bits : List Bool) :
    (readUnary bits).isSome ↔ (indexOnes.apply false bits).length < bits.length := by
  cases hu : readUnary bits with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_lt]
    have hrep := EvalCircuitTM.readUnary_none_eq bits hu
    have hones : ∀ k, indexOnes.apply false (List.replicate k true) = List.replicate k true := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => exact congrArg (List.cons true) ih
    have h1 : indexOnes.apply false bits = List.replicate bits.length true := by
      conv_lhs => rw [hrep]
      exact hones bits.length
    rw [h1]; simp
  | some p =>
    obtain ⟨n, rest⟩ := p
    rw [readUnary_prefix hu, first_ones]
    simp [unary_length]; omega

theorem readUnary_some_vals {bits rest : List Bool} {n : Nat} (h : readUnary bits = some (n, rest)) :
    (indexOnes.apply false bits).length = n ∧ bits.drop (n + 1) = rest := by
  rw [readUnary_prefix h, first_ones, List.length_replicate, List.drop_left' (unary_length n)]
  exact ⟨rfl, rfl⟩

/-! ### 3. `BitEmit` combinators for frames, `frameWords`, `RawSystem`, `Signs`, `Nat` -/

section BitEmitHelpers

variable {A : Type} {s : A → List Bool}

theorem mkFrame {f g : A → List Bool} (hf : Writes s f) (hg : Writes s g) :
    Writes s (fun a => frame (f a) (g a)) :=
  (hf.length.unary.append hf).append hg

theorem hasUnary_tests {w : A → List Bool} (hw : Writes s w) :
    Tests s (fun a => (readUnary (w a)).isSome) :=
  (hw.ones.lt hw.length).same fun a => Bool.eq_iff_iff.mpr (by
    rw [decide_eq_true_eq, ← readUnary_eq_indexOnes])

theorem count_replicate {n : A → Nat} (hn : Counts s n) (b : Bool) :
    Writes s (fun a => List.replicate (n a) b) :=
  (Writes.loop hn (f := fun _ _ => [b]) (Writes.fixed _ [b])).eq fun a => by
    induction n a with
    | zero => rfl
    | succ k ih => simp [List.range_succ, ih, List.replicate_succ']

theorem list_eq_tests {f g : A → List Bool} (hf : Writes s f) (hg : Writes s g) :
    Tests s (fun a => decide (f a = g a)) := by
  have heqLen := hf.length.equal hg.length
  let lenF := fun a => (f a).length
  have hall := Tests.every hf.length
    (fun a (i : Fin (lenF a)) => (f a)[i.val]?.getD false == (g a)[i.val]?.getD false)
    (((hf.row lenF).bit (Counts.column s lenF)).beq ((hg.row lenF).bit (Counts.column s lenF)))
  exact (heqLen.and hall).same fun a => Bool.eq_iff_iff.mpr (by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨hlen, hb⟩
      apply List.ext_getElem hlen
      intro i hi₁ hi₂
      have hbi := hb ⟨i, hi₁⟩
      simpa [hi₁, hi₂] using hbi
    · intro h; exact ⟨congrArg List.length h, fun _ => by rw [h]⟩)

theorem isPrefix_tests {f g : A → List Bool} (hf : Writes s f) (hg : Writes s g) :
    Tests s (fun a => decide (f a <+: g a)) := by
  have hle := hf.length.le hg.length
  have htake := list_eq_tests hf (hg.take hf.length)
  exact (hle.and htake).same fun a => Bool.eq_iff_iff.mpr (by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ht⟩; exact ⟨(g a).drop (f a).length, by
        have := List.take_append_drop (f a).length (g a)
        rwa [← ht] at this⟩
    · rintro ⟨t, ht⟩; exact ⟨by rw [← ht]; simp, by rw [← ht]; simp⟩)

theorem validCircuit_tests {n : A → Nat} {code : A → List Bool}
    (hn : Counts s n) (hc : Writes s code) :
    Tests s (fun a => decide ((EvalCircuitTM.spec (unary (n a) ++ List.replicate (n a) false ++ code a)).length = 1)) := by
  have zeros := count_replicate hn false
  have out := ((hn.unary.append zeros).append hc).map evalCircuit_computes
  exact out.length.equal (Counts.constant s 1)

theorem validCircuit_spec {n : Nat} (code : List Bool) :
    decide ((EvalCircuitTM.spec (unary n ++ List.replicate n false ++ code)).length = 1) = true ↔
      ∃ C : BooleanCircuit n, readCircuit n code = some (C, []) := by
  have hrep : List.replicate n false = List.ofFn (fun _ : Fin n => false) := by simp
  rw [hrep, EvalCircuitTM.spec_input]
  cases readCircuit n code with
  | none => simp
  | some p => obtain ⟨C, suf⟩ := p; cases suf <;> simp

theorem evalCircuit_tests {n : A → Nat} {x : ∀ a, Transcript (n a)} {code : A → List Bool}
    (hn : Counts s n) (hx : Writes s (fun a => List.ofFn (x a))) (hc : Writes s code) :
    Tests s (fun a =>
      match readCircuit (n a) (code a) with
      | some (C, []) => C.eval (x a)
      | _ => false) := by
  have out := ((hn.unary.append hx).append hc).map evalCircuit_computes
  exact out.head.same fun a => by
    rw [EvalCircuitTM.spec_input]
    cases readCircuit (n a) (code a) with
    | none => rfl
    | some p => obtain ⟨C, suf⟩ := p; cases suf <;> rfl

/-- Evaluate `RawSATBatch.paddedCircuit` in `BitEmit` via `EvalCircuitTM`. -/
theorem evalSATWord_tests {wBits : A → Nat} {x : ∀ a, Transcript (wBits a)} {word : A → List Bool}
    (hw : Counts s wBits) (hx : Writes s (fun a => List.ofFn (x a))) (hword : Writes s word) :
    Tests s (fun a => (paddedCircuit (wBits a) (word a)).eval (x a)) := by
  let nv := fun a => (indexOnes.apply false (word a)).length
  have hu := hasUnary_tests hword
  have hn : Counts s nv := hword.ones
  have hbody := hword.drop (hn.add (Counts.constant s 1))
  have hxpref := hx.take hn
  have hwrapped := ((Writes.fixed s (unary 1)).append hn.unary).append hbody
  have heval := ((hn.unary.append hxpref).append hwrapped).map evalCircuit_computes
  refine (hu.and ((hn.le hw).and heval.head)).same fun a => ?_
  simp only [paddedCircuit, SATQueryCertificate.read, bind]
  cases hr : readUnary (word a) with
  | none => simp [BooleanCircuit.eval_constant]
  | some pair =>
    obtain ⟨m, b⟩ := pair
    obtain ⟨hm, hb⟩ := readUnary_some_vals hr
    have hmeq : nv a = m := hm
    have hm' : (indexOnes.apply false (word a)).length = m := hm
    simp only [Option.bind_some, Option.isSome_some, Bool.true_and]
    change (decide ((indexOnes.apply false (word a)).length ≤ wBits a) &&
      (EvalCircuitTM.spec (unary (indexOnes.apply false (word a)).length ++
        (List.ofFn (x a)).take (indexOnes.apply false (word a)).length ++
        (unary 1 ++ unary (indexOnes.apply false (word a)).length ++
          (word a).drop ((indexOnes.apply false (word a)).length + 1)))).headD false) = _
    simp only [hm']
    by_cases hle : m ≤ wBits a
    · simp only [hle, decide_true, Bool.true_and]
      let xv : Transcript m := fun i => x a (i.castLE hle)
      have hxp : (List.ofFn (x a)).take m = List.ofFn xv := by
        apply List.ext_getElem
        · simp; exact hle
        · intro i _ _; simp [xv]
      have hrc : readCircuit m (unary 1 ++ unary m ++ b) =
          (readFormula m b.length b).map fun p => (BooleanCircuit.ofFormula p.1, p.2) :=
        SATWitnessVerificationTM.read_formula_as_circuit m b
      rw [hb, hxp, EvalCircuitTM.spec_input, hrc]
      cases hf : readFormula m b.length b with
      | none => simp [BooleanCircuit.eval_constant]
      | some fp =>
        obtain ⟨f, tail⟩ := fp
        cases tail with
        | cons _ _ => simp [BooleanCircuit.eval_constant]
        | nil => simp [hle, BooleanCircuit.eval_ofFormula, UnboundedFormula.rename_inputs_eval, xv]
    · simp only [hle, decide_false, Bool.false_and]
      cases hf : readFormula m b.length b with
      | none => simp [BooleanCircuit.eval_constant]
      | some fp =>
        obtain ⟨f, tail⟩ := fp
        cases tail <;> simp [hle, BooleanCircuit.eval_constant]

/-- One step stripping a single framed block `unary len ++ block` from `true :: rest`. -/
def stripBlockState : List Bool → List Bool
  | false :: rest => false :: rest
  | true :: rest =>
    match readUnary rest with
    | none => false :: rest
    | some (len, tail) =>
      if len ≤ tail.length then true :: tail.drop len else false :: rest
  | [] => []

private theorem stripBlock_computes : Computes stripBlockState := by
  let idW := Writes.input (id : List Bool → List Bool)
  have hnonempty := (Counts.constant (id : List Bool → List Bool) 0).lt idW.length
  have hok := idW.head
  have hrest := idW.drop (Counts.constant _ 1)
  have hu := hasUnary_tests hrest
  have hlen := hrest.ones
  have htail := hrest.drop (hlen.add (Counts.constant _ 1))
  have hfit := hlen.le htail.length
  have hstepOk := Writes.branch (hu.and hfit)
    ((Writes.fixed _ [true]).append (htail.drop hlen))
    ((Writes.fixed _ [false]).append hrest)
  have hbody := Writes.branch hok hstepOk ((Writes.fixed _ [false]).append hrest)
  exact (Writes.branch hnonempty hbody (Writes.fixed _ []) |>.eq fun w => by
    cases w with
    | nil => rfl
    | cons b r =>
      cases b with
      | false => rfl
      | true =>
        simp only [id_eq, List.length_cons, Nat.zero_lt_succ, decide_true, ↓reduceIte,
          List.headD_cons, List.drop_succ_cons, List.drop_zero, stripBlockState,
          Bool.and_eq_true, decide_eq_true_eq]
        cases hr : readUnary r with
        | none => simp
        | some p =>
          obtain ⟨l, t⟩ := p
          obtain ⟨hl, ht⟩ := readUnary_some_vals hr
          simp only [Option.isSome_some, true_and, hl, ht]
          split_ifs <;> rfl).computes

private theorem stripBlock_len (u : List Bool) : (stripBlockState u).length ≤ u.length := by
  cases u with
  | nil => exact le_rfl
  | cons b r =>
    cases b with
    | false => exact le_rfl
    | true =>
      simp only [stripBlockState]
      cases hr : readUnary r with
      | none => exact le_rfl
      | some p =>
        obtain ⟨l, t⟩ := p
        have hlen := readUnary_length hr
        dsimp only; split_ifs <;> simp; omega

theorem isValidFrameWords_tests {w : A → List Bool} (hw : Writes s w) :
    Tests s (fun a => (readFrameWords (w a)).isSome) := by
  let cnt := fun a => (indexOnes.apply false (w a)).length
  let tail := fun a => (w a).drop (cnt a + 1)
  have hu := hasUnary_tests hw
  have hcnt : Counts s cnt := hw.ones
  have htail : Writes s tail := hw.drop (hcnt.add (Counts.constant s 1))
  have hiter := Writes.iterate hcnt (fun a k => stripBlockState^[k] (true :: tail a))
    ((Writes.fixed s [true]).append htail)
    ((Writes.input _).map stripBlock_computes |>.eq fun z => (Function.iterate_succ_apply' _ _ _).symm)
    (fun a i _ => by rw [Function.iterate_succ_apply']; exact stripBlock_len _)
  have hisDone := list_eq_tests hiter (Writes.fixed s [true])
  refine (hu.and hisDone).same fun a => Bool.eq_iff_iff.mpr ?_
  have heq : ∀ c body, stripBlockState^[c] (true :: body) = [true] ↔ (readWordBlocks c body).isSome := by
    intro c; induction c with
    | zero => intro body; cases body <;> simp [readWordBlocks]
    | succ c ih =>
      intro body
      rw [Function.iterate_succ_apply]
      have hfalse : ∀ k r, stripBlockState^[k] (false :: r) ≠ [true] := by
        intro k; induction k with
        | zero => intro _ h; cases h
        | succ k ihk => intro r; rw [Function.iterate_succ_apply]; exact ihk r
      simp only [stripBlockState, readWordBlocks, bind]
      cases hr : readUnary body with
      | none => simp [hfalse]
      | some p =>
        obtain ⟨l, t⟩ := p
        simp only [Option.bind_some]
        split_ifs with fit
        · have hbind : ((readWordBlocks c (t.drop l)).bind (fun rest => some (t.take l :: rest))).isSome =
              (readWordBlocks c (t.drop l)).isSome := by
            cases readWordBlocks c (t.drop l) <;> rfl
          rw [Option.pure_def, hbind, ih]
        · simp [hfalse]
  simp only [Bool.and_eq_true, decide_eq_true_eq, readFrameWords, bind]
  cases hr : readUnary (w a) with
  | none => simp
  | some p =>
    obtain ⟨c, t⟩ := p
    obtain ⟨hc, ht⟩ := readUnary_some_vals hr
    simp only [Option.isSome_some, true_and, Option.bind_some, cnt, tail, hc, ht, heq]

/-- Extract the `i`-th word of `frameWords ws` (default `[]` if out of range or malformed). -/
def nthFrameWord (code : List Bool) (i : Nat) : List Bool :=
  let cnt := (indexOnes.apply false code).length
  let body := code.drop (cnt + 1)
  match stripBlockState^[i] (true :: body) with
  | true :: rest =>
    let len := (indexOnes.apply false rest).length
    (rest.drop (len + 1)).take len
  | _ => []

theorem nthFrameWord_writes {code : A → List Bool} {i : A → Nat}
    (hc : Writes s code) (hi : Counts s i) :
    Writes s (fun a => nthFrameWord (code a) (i a)) := by
  let body := fun a => (code a).drop ((indexOnes.apply false (code a)).length + 1)
  have hbody : Writes s body := hc.drop (hc.ones.add (Counts.constant s 1))
  have hst := Writes.iterate hi (fun a k => stripBlockState^[k] (true :: body a))
    ((Writes.fixed s [true]).append hbody)
    ((Writes.input _).map stripBlock_computes |>.eq fun z => (Function.iterate_succ_apply' _ _ _).symm)
    (fun a k _ => by rw [Function.iterate_succ_apply']; exact stripBlock_len _)
  have hrest := hst.drop (Counts.constant s 1)
  have hlen := hrest.ones
  have hword := (hrest.drop (hlen.add (Counts.constant s 1))).take hlen
  refine (Writes.branch hst.head hword (Writes.fixed s [])).eq fun a => ?_
  unfold nthFrameWord
  cases hs : stripBlockState^[i a] (true :: body a) with
  | nil => simp [hs, body]
  | cons b r => cases b <;> simp [hs, body]

theorem nthFrameWord_eq {ws : List (List Bool)} (i : Nat) (hi : i < ws.length) :
    nthFrameWord (frameWords ws) i = ws[i] := by
  have hstrip : ∀ (xs : List (List Bool)) (k : Nat), k < xs.length →
      stripBlockState^[k] (true :: xs.flatMap fun w => unary w.length ++ w) =
        true :: (xs.drop k).flatMap fun w => unary w.length ++ w := by
    intro xs k
    induction k generalizing xs with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      cases xs with
      | nil => simp at hk
      | cons x xs =>
        rw [Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc]
        simp only [stripBlockState, readUnary_encode, List.length_append, Nat.le_add_right,
          ↓reduceIte, List.drop_left, List.drop_succ_cons]
        exact ih xs (by simp at hk; omega)
  unfold nthFrameWord frameWords
  simp only [first_ones, List.length_replicate, List.drop_left' (unary_length _)]
  rw [hstrip ws i hi]
  simp only [List.drop_eq_getElem_cons hi, List.flatMap_cons, List.append_assoc,
    first_ones, List.length_replicate, List.drop_left' (unary_length _), List.take_left]

theorem frameWords_writes {n : A → Nat} (hn : Counts s n) (ws : ∀ a, Fin (n a) → List Bool)
    (hw : Writes (rowInput s n) (fun z => ws z.1 z.2)) :
    Writes s (fun a => frameWords (List.ofFn (ws a))) := by
  have hbody := Writes.rows hn (fun a i => unary (ws a i).length ++ ws a i)
    (hw.length.unary.append hw)
  exact (hn.unary.append hbody).eq fun a => by
    simp [frameWords, List.ofFn_eq_map, List.flatMap_map]

theorem rawSystem_encode_writes {q w : A → Nat} (hq : Counts s q) (hw : Counts s w)
    (V : ∀ a (i : Fin (q a)), BooleanCircuit (i.val + w a))
    (hV : Writes (rowInput s q) (fun z => encodeCircuit (V z.1 z.2))) :
    Writes s (fun a => RawSystem.encode ⟨q a, w a, V a⟩) :=
  (hq.unary.append hw.unary).append (frameWords_writes hq _ hV)

theorem isValidRawSystem_tests {code : A → List Bool} (hc : Writes s code) :
    Tests s (fun a => (RawSystem.decode (code a)).isSome) := by
  let q := fun a => (indexOnes.apply false (code a)).length
  let r1 := fun a => (code a).drop (q a + 1)
  let w := fun a => (indexOnes.apply false (r1 a)).length
  let r2 := fun a => (r1 a).drop (w a + 1)
  let cnt := fun a => (indexOnes.apply false (r2 a)).length
  have h1 := hasUnary_tests hc
  have hq : Counts s q := hc.ones
  have hr1 : Writes s r1 := hc.drop (hq.add (Counts.constant s 1))
  have h2 := hasUnary_tests hr1
  have hw : Counts s w := hr1.ones
  have hr2 : Writes s r2 := hr1.drop (hw.add (Counts.constant s 1))
  have h3 := isValidFrameWords_tests hr2
  have hcnt : Tests s (fun a => decide (cnt a = q a)) := hr2.ones.equal hq
  have hnth := nthFrameWord_writes (hr2.row q) (Counts.column s q)
  have harity := (Counts.column s q).add (hw.row q)
  have hall := Tests.every hq (fun a i =>
      decide ((EvalCircuitTM.spec (unary (i.val + w a) ++ List.replicate (i.val + w a) false ++
        nthFrameWord (r2 a) i.val)).length = 1))
    (validCircuit_tests harity hnth)
  refine (h1.and (h2.and (h3.and (hcnt.and hall)))).same fun a => Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, RawSystem.decode, bind]
  cases hqu : readUnary (code a) with
  | none => simp
  | some p1 =>
    obtain ⟨qv, r1v⟩ := p1
    obtain ⟨hq1, hr1v⟩ := readUnary_some_vals hqu
    have hq' : q a = qv := hq1
    have hr1' : r1 a = r1v := by dsimp [r1]; rw [hq', hr1v]
    simp only [Option.isSome_some, true_and, Option.bind_some, hq', hr1']
    cases hwu : readUnary r1v with
    | none =>
      have : (readUnary (r1 a)).isSome = false := by rw [hr1', hwu]; rfl
      simp
    | some p2 =>
      obtain ⟨wv, r2v⟩ := p2
      obtain ⟨hw1, hr2v⟩ := readUnary_some_vals hwu
      have hw' : w a = wv := by dsimp [w]; rw [hr1', hw1]
      have hr2' : r2 a = r2v := by dsimp [r2]; rw [hw', hr1', hr2v]
      simp only [Option.isSome_some, true_and, Option.bind_some]
      cases hws : readFrameWords r2v with
      | none =>
        have : (readFrameWords (r2 a)).isSome = false := by rw [hr2', hws]; rfl
        simp [this]
      | some ws =>
        have hf := RawSATBatch.read_frame_exact hws
        have hcnt' : cnt a = ws.length := by
          dsimp [cnt]; rw [hr2', hf, frameWords, first_ones, List.length_replicate]
        have hbind : ((RawSystem.decodeCircuits 0 wv qv ws).bind
            (fun cs => some ({ q := qv, witnessBits := wv, verify := fun i => cast (by simp) (cs i) } : RawSystem))).isSome =
            (RawSystem.decodeCircuits 0 wv qv ws).isSome := by
          cases RawSystem.decodeCircuits 0 wv qv ws <;> rfl
        simp only [Option.isSome_some, true_and, Option.bind_some, Option.pure_def, hbind,
          hcnt', hw', hr2', hws, decodeCircuits_iff]
        apply and_congr_right
        intro hlen
        have hqeq : q a = qv := hq'
        constructor
        · intro hall' i
          have hci := hall' (i.cast hqeq.symm)
          rw [← validCircuit_spec]
          have hi : i.val < ws.length := hlen ▸ i.isLt
          simpa [Nat.zero_add, hf, nthFrameWord_eq i.val hi, hi] using hci
        · intro hall' i
          have hi : i.val < ws.length := by rw [hlen, ← hqeq]; exact i.isLt
          obtain ⟨C, hC⟩ := hall' (i.cast hqeq)
          have hvs : decide ((EvalCircuitTM.spec (unary (i.val + wv) ++ List.replicate (i.val + wv) false ++
              nthFrameWord r2v i.val)).length = 1) = true := by
            rw [validCircuit_spec, hf, nthFrameWord_eq i.val hi]
            have hC' : readCircuit (0 + i.val + wv) ws[i.val] = some (C, []) := by
              simpa [hi] using hC
            have hCast : ∀ {a b : Nat} (he : a = b) (C0 : BooleanCircuit a) (xs : List Bool),
                readCircuit a xs = some (C0, []) →
                readCircuit b xs = some (cast (congrArg BooleanCircuit he) C0, []) := by
              rintro _ _ rfl _ _ h; exact h
            exact ⟨cast (congrArg BooleanCircuit (by simp : 0 + i.val + wv = i.val + wv)) C,
              hCast (by simp) C _ hC'⟩
          simpa using hvs

theorem rawSystem_params_writes {F : A → RawSystem} (hF : Writes s (fun a => (F a).encode)) :
    Counts s (fun a => (F a).q) ∧ Counts s (fun a => (F a).witnessBits) ∧
      Writes s (fun a => frameWords (List.ofFn fun j => encodeCircuit ((F a).verify j))) := by
  obtain ⟨hq, r1⟩ := Writes.splitUnary (n := fun a => (F a).q)
    (w := fun a => unary (F a).witnessBits ++ frameWords (List.ofFn fun j => encodeCircuit ((F a).verify j)))
    (hF.eq fun a => by simp [RawSystem.encode, List.append_assoc])
  obtain ⟨hw, hfw⟩ := Writes.splitUnary (n := fun a => (F a).witnessBits) r1
  exact ⟨hq, hw, hfw⟩

theorem evalRawVerify_tests {F : A → RawSystem}
    (hF : Writes s (fun a => (F a).encode))
    (i : ∀ a, Fin (F a).q) (hi : Counts s (fun a => (i a).val))
    (h : ∀ a, History (i a)) (hh : Writes s (fun a => List.ofFn (h a)))
    (w : ∀ a, Transcript (F a).witnessBits) (hw : Writes s (fun a => List.ofFn (w a))) :
    Tests s (fun a => ((F a).verify (i a)).eval (Fin.append (h a) (w a))) := by
  obtain ⟨_, hwb, hfw⟩ := rawSystem_params_writes hF
  have cbits := nthFrameWord_writes hfw hi
  have inp : Writes s (fun a => List.ofFn (Fin.append (h a) (w a))) :=
    (hh.append hw).eq fun a => (list_ofFn_finAppend (h a) (w a)).symm
  refine (evalCircuit_tests (hi.add hwb) inp cbits).same fun a => ?_
  have hrc := readCircuit_encode ((F a).verify (i a)) []
  rw [List.append_nil] at hrc
  rw [nthFrameWord_eq (i a).val (by simp), List.getElem_ofFn, hrc]

private theorem finProd_val {m n : Nat} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).val = n * i.val + j.val := by
  simp [finProdFinEquiv]
  omega

theorem readSign_pos_tests {q : A → Nat} {gBits : A → List Bool}
    (hq : Counts s q) (hg : Writes s gBits)
    (i : ∀ a, Fin (q a)) (j : ∀ a, Fin (i a).val)
    (hi : Counts s (fun a => (i a).val)) (hj : Counts s (fun a => (j a).val)) :
    Tests s (fun a => (ThresholdEncoding.readSigns (q a) (gBits a)).positive (i a) (j a)) :=
  (hg.bit ((hq.mul hi).add hj)).same fun a => by
    simp only [ThresholdEncoding.readSigns, ThresholdEncoding.readSign,
      ThresholdEncoding.readTable, List.getD_eq_getElem?_getD, finProd_val]

theorem readSign_neg_tests {q : A → Nat} {gBits : A → List Bool}
    (hq : Counts s q) (hg : Writes s gBits)
    (i : ∀ a, Fin (q a)) (j : ∀ a, Fin (i a).val)
    (hi : Counts s (fun a => (i a).val)) (hj : Counts s (fun a => (j a).val)) :
    Tests s (fun a => (ThresholdEncoding.readSigns (q a) (gBits a)).negative (i a) (j a)) :=
  ((hg.drop (hq.mul hq)).bit ((hq.mul hi).add hj)).same fun a => by
    simp only [ThresholdEncoding.readSigns, ThresholdEncoding.readSign,
      ThresholdEncoding.readTable, List.getD_eq_getElem?_getD, finProd_val]

theorem encodeSigns_writes {q : A → Nat} (hq : Counts s q)
    (G : ∀ a, Signs (q a))
    (hpos : Tests (rowInput s (fun a => q a * q a)) (fun z =>
      let ij := finProdFinEquiv.symm z.2
      if h : ij.2.val < ij.1.val then (G z.1).positive ij.1 ⟨ij.2.val, h⟩ else false))
    (hneg : Tests (rowInput s (fun a => q a * q a)) (fun z =>
      let ij := finProdFinEquiv.symm z.2
      if h : ij.2.val < ij.1.val then (G z.1).negative ij.1 ⟨ij.2.val, h⟩ else false)) :
    Writes s (fun a => encodeSigns (G a)) :=
  (Writes.digits (hq.mul hq) _ hpos).append (Writes.digits (hq.mul hq) _ hneg)

theorem signCount_counts {q : A → Nat} {gBits : A → List Bool}
    (hq : Counts s q) (hg : Writes s gBits) :
    Counts s (fun a => signCount (ThresholdEncoding.readSigns (q a) (gBits a))) := by
  let q2 := fun a => q a * q a
  have hq2 : Counts s q2 := hq.mul hq
  have rowQ := hq.row q2
  have rowG := hg.row q2
  have col := Counts.column s q2
  have ci := col.div rowQ
  have cj := col.mod rowQ
  have hlt := cj.lt ci
  have pbit := (rowG.bit ((rowQ.mul ci).add cj)).and hlt
  have nbit := ((rowG.drop (rowQ.mul rowQ)).bit ((rowQ.mul ci).add cj)).and hlt
  have tot := (hq2.filter (fun a slot =>
      (gBits a)[q a * (slot.val / q a) + slot.val % q a]?.getD false &&
        decide (slot.val % q a < slot.val / q a)) pbit).add
    (hq2.filter (fun a slot =>
      ((gBits a).drop (q a * q a))[q a * (slot.val / q a) + slot.val % q a]?.getD false &&
        decide (slot.val % q a < slot.val / q a)) nbit)
  refine tot.same fun a => ?_
  unfold signCount
  simp only [Finset.sum_add_distrib]
  have hsum : ∀ (f : Fin (q a) → Fin (q a) → Bool),
      (∑ slot : Fin (q a * q a),
        if f (finProdFinEquiv.symm slot).1 (finProdFinEquiv.symm slot).2 &&
          decide ((finProdFinEquiv.symm slot).2.val < (finProdFinEquiv.symm slot).1.val) then 1 else 0) =
      ∑ i : Fin (q a), ∑ j : Fin i.val, if f i ⟨j.val, j.isLt.trans i.isLt⟩ then 1 else 0 := by
    intro f
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_def, Fin.sum_univ_def]
    have hl : ∀ (m : Nat) (g : Fin m → Nat), ((List.finRange m).map g).sum =
        ((List.range m).map (fun k => if hk : k < m then g ⟨k, hk⟩ else 0)).sum := by
      intro m g; rw [← map_range, List.map_map]
      apply congrArg List.sum; apply List.map_congr_left; intro x _; simp
    have hrng : List.range (q a) = List.range i.val ++ (List.range (q a - i.val)).map (i.val + ·) := by
      conv_lhs => rw [← Nat.add_sub_cancel' i.isLt.le, List.range_add]
    rw [hl (q a), hl i.val, hrng, List.map_append, List.sum_append]
    have hzero : ((List.range (q a - i.val)).map (i.val + ·) |>.map (fun k =>
        if hk : k < q a then
          if f i ⟨k, hk⟩ && decide (k < i.val) then 1 else 0
        else 0)).sum = 0 := by
      apply List.sum_eq_zero; intro y hy
      rw [List.map_map] at hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      change (if hk : i.val + x < q a then
        if f i ⟨i.val + x, hk⟩ && decide (i.val + x < i.val) then 1 else 0 else 0) = 0
      split_ifs <;> simp at *
    rw [hzero, Nat.add_zero]
    apply congrArg List.sum; apply List.map_congr_left; intro k hk
    have hki : k < i.val := List.mem_range.mp hk
    simp [hki, hki.trans i.isLt]
  have hsymm1 (slot : Fin (q a * q a)) : (finProdFinEquiv.symm slot).1.val = slot.val / q a := rfl
  have hsymm2 (slot : Fin (q a * q a)) : (finProdFinEquiv.symm slot).2.val = slot.val % q a := rfl
  congr 1
  · have h1 := hsum (fun i j => (gBits a)[q a * i.val + j.val]?.getD false)
    simp only [hsymm1, hsymm2] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [ThresholdEncoding.readSigns, ThresholdEncoding.readSign,
      ThresholdEncoding.readTable, List.getD_eq_getElem?_getD, finProd_val]
  · have h2 := hsum (fun i j => ((gBits a).drop (q a * q a))[q a * i.val + j.val]?.getD false)
    simp only [hsymm1, hsymm2] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [ThresholdEncoding.readSigns, ThresholdEncoding.readSign,
      ThresholdEncoding.readTable, List.getD_eq_getElem?_getD, finProd_val]

theorem isValidGraphInstance_tests {code : A → List Bool} (hc : Writes s code) :
    Tests s (fun a => (decodeGraphInstance (code a)).isSome) := by
  let len := fun a => (indexOnes.apply false (code a)).length
  let r0 := fun a => (code a).drop (len a + 1)
  let fBits := fun a => (r0 a).take (len a)
  let gBits := fun a => (r0 a).drop (len a)
  let q := fun a => (indexOnes.apply false (fBits a)).length
  have hu := hasUnary_tests hc
  have hlen : Counts s len := hc.ones
  have hr0 : Writes s r0 := hc.drop (hlen.add (Counts.constant s 1))
  have hfit := hlen.le hr0.length
  have hfBits : Writes s fBits := hr0.take hlen
  have hgBits : Writes s gBits := hr0.drop hlen
  have hf := isValidRawSystem_tests hfBits
  have hq : Counts s q := hfBits.ones
  have hg := hgBits.length.equal ((Counts.constant s 2).mul (hq.mul hq))
  refine (hu.and (hfit.and (hf.and hg))).same fun a => Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, decodeGraphInstance, bind]
  cases hr : readUnary (code a) with
  | none => simp
  | some p =>
    obtain ⟨l, r⟩ := p
    obtain ⟨hl, hr'⟩ := readUnary_some_vals hr
    have hl' : len a = l := hl
    have hr'' : r0 a = r := by dsimp [r0]; rw [hl', hr']
    have hfb : fBits a = r.take l := by dsimp [fBits]; rw [hr'', hl']
    have hgb : gBits a = r.drop l := by dsimp [gBits]; rw [hr'', hl']
    simp only [Option.isSome_some, true_and, Option.bind_some, hl', hr'']
    split_ifs with hle
    · simp only [hle, true_and]
      cases hF : RawSystem.decode (r.take l) with
      | none => simp [hfb, hF]
      | some F =>
        have hFE : r.take l = F.encode := rawSystem_decode_exact hF
        have hq' : q a = F.q := by
          dsimp [q]; rw [hfb, hFE, RawSystem.encode, List.append_assoc, first_ones, List.length_replicate]
        simp only [Option.isSome_some, true_and, Option.bind_some, hfb, hgb, hF, hq']
        by_cases hgl : (r.drop l).length = 2 * (F.q * F.q)
        · simp [hgl]
        · simp only [List.length_drop] at hgl
          simp [hgl]
    · simp [hle]

theorem localLE_raw_checks {q : A → Nat} {gBits : A → List Bool}
    (hq : Counts s q) (hg : Writes s gBits)
    (i : ∀ a, Fin (q a)) (hi : Counts s (fun a => (i a).val))
    (p q' : ∀ a, History (i a))
    (hp : Writes s (fun a => List.ofFn (p a)))
    (hp' : Writes s (fun a => List.ofFn (q' a))) :
    Checks s (fun a => LocalLE (ThresholdEncoding.readSigns (q a) (gBits a)).graph (i a) (p a) (q' a)) := by
  let iv := fun a => (i a).val
  have hpj := Tests.digit (f := fun z : Rows iv => p z.1) (hp.row iv) (fun z => z.2) (Counts.column s iv)
  have hqj := Tests.digit (f := fun z : Rows iv => q' z.1) (hp'.row iv) (fun z => z.2) (Counts.column s iv)
  have hpos := readSign_pos_tests (hq.row iv) (hg.row iv) (fun z : Rows iv => i z.1) (fun z => z.2)
    (hi.row iv) (Counts.column s iv)
  have hneg := readSign_neg_tests (hq.row iv) (hg.row iv) (fun z : Rows iv => i z.1) (fun z => z.2)
    (hi.row iv) (Counts.column s iv)
  have step : Tests (rowInput s iv) (fun z =>
      (!(ThresholdEncoding.readSigns (q z.1) (gBits z.1)).positive (i z.1) z.2 || (!p z.1 z.2 || q' z.1 z.2)) &&
      (!(ThresholdEncoding.readSigns (q z.1) (gBits z.1)).negative (i z.1) z.2 || (!q' z.1 z.2 || p z.1 z.2))) :=
    (hpos.not.or (hpj.not.or hqj)).and (hneg.not.or (hqj.not.or hpj))
  refine (Tests.every hi (fun a (j : Fin (iv a)) =>
      (!(ThresholdEncoding.readSigns (q a) (gBits a)).positive (i a) j || (!p a j || q' a j)) &&
      (!(ThresholdEncoding.readSigns (q a) (gBits a)).negative (i a) j || (!q' a j || p a j)))
    step).check fun a => ?_
  simp only [decide_eq_true_eq, LocalLE, Signs.graph,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true]
  refine forall_congr' fun j => ?_
  tauto

theorem localLE_checks {q : A → Nat} (hq : Counts s q)
    {G : ∀ a, Signs (q a)} (hg : Writes s (fun a => encodeSigns (G a)))
    (i : ∀ a, Fin (q a)) (hi : Counts s (fun a => (i a).val))
    (p q' : ∀ a, History (i a))
    (hp : Writes s (fun a => List.ofFn (p a)))
    (hp' : Writes s (fun a => List.ofFn (q' a))) :
    Checks s (fun a => LocalLE (G a).graph (i a) (p a) (q' a)) :=
  (localLE_raw_checks hq hg i hi p q' hp hp').congr fun a => by
    have hrs : ThresholdEncoding.readSigns (q a) (encodeSigns (G a)) = G a := by
      simpa using readSigns_encode (G a) []
    rw [hrs]

theorem prefixCertified_checks {F : A → RawSystem}
    (hF : Writes s (fun a => (F a).encode))
    (i : ∀ a, Fin (F a).q) (hi : Counts s (fun a => (i a).val))
    (p : ∀ a, History (i a)) (hp : Writes s (fun a => List.ofFn (p a)))
    (α : ∀ a, Transcript ((F a).q * (F a).witnessBits))
    (hα : Writes s (fun a => List.ofFn (α a))) :
    Checks s (fun a => ∀ j : Fin (i a).val, p a j = true →
      ((F a).verify ⟨j.val, j.isLt.trans (i a).isLt⟩).eval
        (Fin.append (fun k : Fin j.val => p a ⟨k.val, k.isLt.trans j.isLt⟩)
          (AdaptiveSATBlocks.readTable (α a) ⟨j.val, j.isLt.trans (i a).isLt⟩)) = true) := by
  let iv := fun a => (i a).val
  have hwb := (rawSystem_params_writes hF).2.1
  have col := Counts.column s iv
  have pj := Tests.digit (f := fun z : Rows iv => p z.1) (hp.row iv) (fun z => z.2) col
  have pref : Writes (rowInput s iv) (fun z =>
      List.ofFn (fun k : Fin z.2.val => p z.1 ⟨k.val, k.isLt.trans z.2.isLt⟩)) :=
    ((hp.row iv).take col).eq fun z => by
      apply List.ext_getElem
      · simp; exact z.2.isLt.le
      · intro k _ _; simp
  have wit := Writes.subrow (hwb.row iv) (hα.row iv)
    (fun z : Rows iv => (⟨z.2.val, z.2.isLt.trans (i z.1).isLt⟩ : Fin (F z.1).q)) col
  have ev := evalRawVerify_tests (hF.row iv)
    (fun z : Rows iv => ⟨z.2.val, z.2.isLt.trans (i z.1).isLt⟩) col _ pref _ wit
  refine (Checks.all hi (fun a j => p a j = true →
      ((F a).verify ⟨j.val, j.isLt.trans (i a).isLt⟩).eval
        (Fin.append (fun k : Fin j.val => p a ⟨k.val, k.isLt.trans j.isLt⟩)
          (AdaptiveSATBlocks.readTable (α a) ⟨j.val, j.isLt.trans (i a).isLt⟩)) = true)
    (pj.isTrue.imp ev.isTrue)).congr fun _ => Iff.rfl

theorem pow_clog_two_le (m : Nat) : 2 ^ Nat.clog 2 m ≤ 2 * m + 1 := by
  by_cases hm : m ≤ 1
  · interval_cases m <;> simp
  · have hpos : 0 < Nat.clog 2 m := by
      rw [Nat.lt_clog_iff_pow_lt (by decide)]; simp; omega
    have hprev : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    have hmul : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [show Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega

theorem nat_size_eq_clog (c : Nat) : c.size = Nat.clog 2 (c + 1) := by
  apply le_antisymm
  · by_cases hc : c = 0
    · subst hc; simp
    · have hpos : 0 < c.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hc)
      have h1 : 2 ^ (c.size - 1) ≤ c := by
        by_contra hlt
        have := Nat.size_le.mpr (Nat.lt_of_not_ge hlt)
        omega
      have hcl : c.size - 1 < Nat.clog 2 (c + 1) :=
        (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
      omega
  · rw [Nat.clog_le_iff_le_pow (by decide)]
    exact Nat.lt_size_self c

theorem encodeNat_writes {K : A → Nat} (hK : Counts s K) :
    Writes s (fun a => encodeNat (K a)) := by
  have hsz := (hK.add (Counts.constant s 1)).clog
  have hcap := ((hK.add (Counts.constant s 1)).mul (Counts.constant s 2)).add (Counts.constant s 1)
  have hpow := hsz.binaryPower hcap fun a => by
    have := pow_clog_two_le (K a + 1); omega
  exact (Writes.binary hsz hpow hK).eq fun a => by
    unfold encodeNat
    generalize (K a).size = m, nat_size_eq_clog (K a) = he
    cases he; rfl

theorem binaryValue_eq_sum {m : Nat} (v : Transcript m) :
    binaryValue v = ∑ i : Fin m, if v i then 2 ^ (m - 1 - i.val) else 0 := by
  induction m with
  | zero => simp [binaryValue]
  | succ m ih =>
    rw [binaryValue, ih (fun j : Fin m => v j.succ), Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have : m - 1 - x.val = m - (x.val + 1) := by omega
    rw [this]

/-- Compare a unary count `c` against a possibly huge big-endian binary `readNat kBits`. -/
theorem countLeReadNat_tests {c : A → Nat} {kBits : A → List Bool}
    (hc : Counts s c) (hk : Writes s kBits) :
    Tests s (fun a => decide (c a ≤ readNat (kBits a))) := by
  let sz := fun a => Nat.clog 2 (c a + 1)
  let cap := fun a => (c a + 1) * 2 + 1
  let klen := fun a => (kBits a).length
  have hsz : Counts s sz := (hc.add (Counts.constant s 1)).clog
  have hcap : Counts s cap :=
    ((hc.add (Counts.constant s 1)).mul (Counts.constant s 2)).add (Counts.constant s 1)
  have hklen : Counts s klen := hk.length
  have col := Counts.column s klen
  have hbit := (hk.row klen).bit col
  have hexp := ((hklen.row klen).sub (Counts.constant _ 1)).sub col
  have hhiBit := Tests.some hklen (fun a (i : Fin (klen a)) =>
      (kBits a)[i.val]?.getD false && decide (sz a ≤ klen a - 1 - i.val))
    (hbit.and ((hsz.row klen).le hexp))
  let loVal (a : A) : Nat :=
    ∑ i : Fin (klen a),
      if (kBits a)[i.val]?.getD false && decide (klen a - 1 - i.val < sz a) then
        2 ^ (klen a - 1 - i.val)
      else 0
  have hlowPow : Counts (rowInput s klen) (fun z =>
      if klen z.1 - 1 - z.2.val < sz z.1 then 2 ^ (klen z.1 - 1 - z.2.val) else 0) := by
    have hclamped : Counts (rowInput s klen) (fun z =>
        if decide (klen z.1 - 1 - z.2.val < sz z.1) then klen z.1 - 1 - z.2.val else 0) :=
      (hexp.lt (hsz.row klen)).weight hexp
    have hp := hclamped.binaryPower (hcap.row klen) fun z => by
      by_cases h : klen z.1 - 1 - z.2.val < sz z.1
      · simp only [decide_eq_true h, ↓reduceIte]
        have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h.le
        have h2 := pow_clog_two_le (c z.1 + 1)
        exact h1.trans (h2.trans (by dsimp [cap]; omega))
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, pow_zero]
        dsimp [cap]; omega
    exact ((hexp.lt (hsz.row klen)).weight hp).same fun z => by
      by_cases h : klen z.1 - 1 - z.2.val < sz z.1 <;> simp [h]
  have hlo : Counts s loVal :=
    Counts.sum hklen (fun a i =>
      if (kBits a)[i.val]?.getD false && decide (klen a - 1 - i.val < sz a) then
        2 ^ (klen a - 1 - i.val)
      else 0)
      ((hbit.weight hlowPow).same fun z => by
        by_cases hb : (kBits z.1)[z.2.val]?.getD false = true <;>
          by_cases hl : klen z.1 - 1 - z.2.val < sz z.1 <;> simp [hb, hl])
  refine (hhiBit.or (hc.le hlo)).same fun a => Bool.eq_iff_iff.mpr ?_
  have hrv : readNat (kBits a) = ∑ i : Fin (klen a),
      if (kBits a)[i.val]?.getD false then 2 ^ (klen a - 1 - i.val) else 0 := by
    rw [readNat, binaryValue_eq_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [klen, i.isLt]
  have hcsz : c a < 2 ^ sz a := by
    dsimp [sz]; rw [← nat_size_eq_clog]; exact Nat.lt_size_self (c a)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
  by_cases hhi : ∃ i : Fin (klen a),
      (kBits a)[i.val]?.getD false = true ∧ sz a ≤ klen a - 1 - i.val
  · obtain ⟨i, hbi, hsi⟩ := hhi
    simp only [show ∃ i : Fin (klen a), (kBits a)[i.val]?.getD false = true ∧
      sz a ≤ klen a - 1 - i.val from ⟨i, hbi, hsi⟩, true_or, true_iff]
    have hle1 : 2 ^ sz a ≤ 2 ^ (klen a - 1 - i.val) := Nat.pow_le_pow_right (by decide) hsi
    have hle2 : (if (kBits a)[i.val]?.getD false then 2 ^ (klen a - 1 - i.val) else 0) ≤
        readNat (kBits a) := by
      rw [hrv]
      exact Finset.single_le_sum (f := fun j : Fin (klen a) =>
        if (kBits a)[j.val]?.getD false then 2 ^ (klen a - 1 - j.val) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [hbi, ↓reduceIte] at hle2
    omega
  · simp only [hhi, false_or]
    have heq : loVal a = readNat (kBits a) := by
      rw [hrv]; refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hbi : (kBits a)[i.val]?.getD false = true
      · have hlt : klen a - 1 - i.val < sz a := by
          by_contra hge; exact hhi ⟨i, hbi, by omega⟩
        simp [hbi, hlt]
      · simp [hbi]
    rw [heq]

/-- Maximum of a unary-counted family over `Fin n`. -/
def maxFin {n : Nat} (f : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc i => max acc (f i)) 0

theorem maxFin_ge {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ maxFin f := by
  have haux : ∀ (xs : List (Fin n)) (init : Nat),
      init ≤ xs.foldl (fun acc j => max acc (f j)) init ∧
      ∀ j ∈ xs, f j ≤ xs.foldl (fun acc j => max acc (f j)) init := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init (f x))
      refine ⟨(le_max_left _ _).trans h1, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact (le_max_right _ _).trans h1
      · exact h2 j hj
  exact (haux (List.finRange n) 0).2 i (List.mem_finRange i)

theorem maxFin_counts {n : A → Nat} (hn : Counts s n) (f : ∀ a, Fin (n a) → Nat)
    (hf : Counts (rowInput s n) (fun z => f z.1 z.2)) :
    Counts s (fun a => maxFin (f a)) := by
  let t := fun a => ∑ i : Fin (n a), f a i
  have htot : Counts s t := Counts.sum hn f hf
  have hhasGt : Tests (rowInput s t) (fun z => decide (∃ i : Fin (n z.1), z.2.val < f z.1 i)) := by
    have hrn := hn.row t
    have hinner : Tests (rowInput (rowInput s t) (fun z => n z.1))
        (fun u => decide (u.1.2.val < f u.1.1 u.2)) := by
      have hu : Writes (rowInput (rowInput s t) (fun z => n z.1))
          (fun u => rowInput s n ⟨u.1.1, u.2⟩) :=
        (Counts.column (rowInput s t) (fun z => n z.1)).unary.append
          (((Writes.input s).row t).row (fun z => n z.1))
      exact ((Counts.column s t).row (fun z => n z.1)).lt
        (hf.pull (fun u : Rows (fun z : Rows t => n z.1) => (⟨u.1.1, u.2⟩ : Rows n)) hu)
    exact (Tests.some hrn (fun z i => decide (z.2.val < f z.1 i)) hinner).same fun z => by simp
  refine (htot.filter (fun a k => decide (∃ i : Fin (n a), k.val < f a i)) hhasGt).same fun a => ?_
  have hle : maxFin (f a) ≤ t a := by
    have haux : ∀ (xs : List (Fin (n a))) (init : Nat),
        init ≤ t a → xs.foldl (fun acc j => max acc (f a j)) init ≤ t a := by
      intro xs; induction xs with
      | nil => intro init hi; exact hi
      | cons x xs ih =>
        intro init hi
        exact ih _ (max_le hi (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)))
    exact haux _ 0 (Nat.zero_le _)
  have hiff : ∀ k : Fin (t a), (∃ i : Fin (n a), k.val < f a i) ↔ k.val < maxFin (f a) := by
    intro k
    constructor
    · rintro ⟨i, hi⟩; exact Nat.lt_of_lt_of_le hi (maxFin_ge (f a) i)
    · intro hk
      have haux : ∀ (xs : List (Fin (n a))) (init : Nat),
          k.val < xs.foldl (fun acc j => max acc (f a j)) init →
          k.val < init ∨ ∃ j ∈ xs, k.val < f a j := by
        intro xs; induction xs with
        | nil => intro init h; exact Or.inl h
        | cons x xs ih =>
          intro init h
          rcases ih (max init (f a x)) h with hm | ⟨j, hj, hkj⟩
          · rcases lt_max_iff.mp hm with h1 | h2
            · exact Or.inl h1
            · exact Or.inr ⟨x, List.mem_cons_self, h2⟩
          · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, hkj⟩
      rcases haux _ 0 hk with h0 | ⟨j, _, hkj⟩
      · omega
      · exact ⟨j, hkj⟩
  simp only [decide_eq_true_eq, hiff]
  rw [Fin.sum_univ_def, show (fun x : Fin (t a) => if x.val < maxFin (f a) then 1 else 0) =
      (fun x : Nat => if x < maxFin (f a) then 1 else 0) ∘ Fin.val from rfl,
    ← List.map_map, map_range]
  have hcount : ∀ (m b : Nat), b ≤ m →
      ((List.range m).map (fun x => if x < b then 1 else 0)).sum = b := by
    intro m; induction m with
    | zero => intro b hb; simp; omega
    | succ m ih =>
      intro b hb
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      by_cases hbm : b ≤ m
      · rw [ih b hbm]; simp [show ¬ m < b by omega]
      · have hbe : b = m + 1 := by omega
        subst hbe
        have heq : (List.range m).map (fun x => if x < m + 1 then 1 else 0) =
            (List.range m).map (fun x => if x < m then 1 else 0) := by
          apply List.map_congr_left; intro x hx
          have := List.mem_range.mp hx
          simp [this, show x < m + 1 by omega]
        rw [heq, ih m le_rfl]; simp
  exact hcount (t a) (maxFin (f a)) hle

/-- Patch a `Computes` function to agree with `[target w]` on all inputs of length `< cut`. -/
theorem computes_patchFinite (cut : Nat) (target : List Bool → Bool)
    {f : List Bool → List Bool} (hf : Computes f) :
    Computes fun w => if w.length < cut then [target w] else f w := by
  have hsingle : ∀ (u : List Bool) (b : Bool) {g : List Bool → List Bool}, Computes g →
      Computes fun w => if w = u then [b] else g w := by
    intro u b g hg
    have ht := list_eq_tests (Writes.input (id : List Bool → List Bool)) (Writes.fixed id u)
    exact (Writes.branch ht (Writes.fixed id [b]) (Writes.from_function hg id) |>.eq fun w => by
      simp).computes
  have hlist : ∀ (us : List (List Bool)) {g : List Bool → List Bool}, Computes g →
      Computes fun w => if w ∈ us then [target w] else g w := by
    intro us
    induction us with
    | nil => intro g hg; simpa using hg
    | cons u us ih =>
      intro g hg
      obtain ⟨G, hG⟩ := hsingle u (target u) (ih hg)
      refine ⟨G, funext fun w => (congrFun hG w).trans ?_⟩
      by_cases hw : w = u <;> simp [hw]
  let allShort : List (List Bool) :=
    (List.range cut).flatMap fun m =>
      (Finset.univ : Finset (Transcript m)).toList.map List.ofFn
  have hmem : ∀ w : List Bool, w ∈ allShort ↔ w.length < cut := by
    intro w
    simp only [allShort, List.mem_flatMap, List.mem_range, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨m, hm, t, rfl⟩; simpa using hm
    · intro hw; exact ⟨w.length, hw, w.get, List.ofFn_get w⟩
  obtain ⟨G, hG⟩ := hlist allShort hf
  exact ⟨G, funext fun w => (congrFun hG w).trans (by simp [hmem])⟩

end BitEmitHelpers

end NPOracle.SemanticGraph
