import Theoretical.Machines.BitOracle.BitOraclePrecomposeModel
import Theoretical.Machines.BitOracle.BitMachineCompose
import Theoretical.Machines.SAT.RawSATBatch
import Theoretical.Machines.Core.TimedMachine

namespace NPOracle.BitOraclePrecompose

open Turing StateTransition BitMachineCompose

variable {A : FinTM2} {input : A.Γ A.k₀ ≃ Bool} {output : A.Γ A.k₁ ≃ Bool} {B : BitOracleTime.Machine}

abbrev Step (input : A.Γ A.k₀ ≃ Bool) (output : A.Γ A.k₁ ≃ Bool)
    (B : BitOracleTime.Machine) (oracle : List Bool → Bool) :=
  (machine A input output B).step oracle

abbrev RunsIn (input : A.Γ A.k₀ ≃ Bool) (output : A.Γ A.k₁ ≃ Bool)
    (B : BitOracleTime.Machine) (oracle : List Bool → Bool) (x y : Cfg A B.base) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime (Step input output B oracle) x (some y) n)

variable {oracle : List Bool → Bool}

private theorem one {x y : Cfg A B.base} (h : Step input output B oracle x = some y) :
    RunsIn input output B oracle x y 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem follow {x y z : Cfg A B.base} {p q : Nat}
    (a : RunsIn input output B oracle x y p) (b : RunsIn input output B oracle y z q) :
    RunsIn input output B oracle x z (p + q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (Step input output B oracle) p q _ _ _ a b⟩

theorem ordinary {c : Cfg A B.base} {label : Label A.Λ B.base.Λ}
    (whereAt : c.l = some label) (quiet : calls B label = false) :
    Step input output B oracle c = (BitMachineCompose.machine A B.base output B.inputAlphabet).step c := by
  unfold Step BitOracleTime.Machine.step
  rw [whereAt]
  change (if calls B label then _ else _) = _
  simp only [quiet, Bool.false_eq_true, ↓reduceIte]
  rfl

noncomputable def firstImage (A : FinTM2) (B : BitOracleTime.Machine) :
    A.Cfg → Cfg A B.base := StackPhaseLink.image (firstPhase A B.base) (fun _ => [])

noncomputable def secondImage (A : FinTM2) (B : BitOracleTime.Machine) :
    B.base.Cfg → Cfg A B.base := StackPhaseLink.image (secondPhase A B.base) (fun _ => [])

theorem first_step {src dst : A.Cfg} (h : A.step src = some dst) :
    Step input output B oracle (firstImage A B src) = some (firstImage A B dst) := by
  obtain ⟨label, reg, tapes⟩ := src
  cases label with
  | none => cases h
  | some label =>
    rw [ordinary (label := .first label) rfl rfl]
    exact StackPhaseLink.embed_step (firstPhase A B.base) (fun _ _ e => Sum.inl.inj e) (fun _ => rfl)
      (fun _ => []) A.m (instructions A B.base output B.inputAlphabet) (fun _ => rfl) h

theorem second_stack (c : TM2.Cfg B.base.Γ B.base.Λ B.base.σ) (k : B.base.K) :
    (secondImage A B c).stk (.inr (some k)) = c.stk k := by
  exact StackPhaseLink.place_here (secondPhase A B.base)
    (fun _ _ e => Option.some.inj (Sum.inr.inj e)) (fun _ => []) c.stk k

theorem second_step {src dst : B.base.Cfg} (h : B.step oracle src = some dst) :
    Step input output B oracle (secondImage A B src) = some (secondImage A B dst) := by
  obtain ⟨label, reg, tapes⟩ := src
  cases label with
  | none => cases h
  | some label =>
    let c : TM2.Cfg B.base.Γ B.base.Λ B.base.σ := ⟨some label, reg, tapes⟩
    have reads := second_stack (A := A) (B := B) c B.queryStack
    cases ask : B.calls label with
    | false =>
      have source : B.base.step c = some dst := by
        simpa only [c, BitOracleTime.Machine.step, ask, Bool.false_eq_true, ↓reduceIte] using h
      change Step input output B oracle (secondImage A B c) = _
      rw [ordinary (label := .second label) rfl ask]
      exact StackPhaseLink.embed_step (secondPhase A B.base) (fun _ _ e => Option.some.inj (Sum.inr.inj e))
        (fun _ => rfl) (fun _ => []) B.base.m (instructions A B.base output B.inputAlphabet) (fun _ => rfl) source
    | true =>
      let reply := oracle ((tapes B.queryStack).map B.queryAlphabet)
      have source : (some (TM2.stepAux (B.resume label reply) reg tapes) : Option B.base.Cfg) = some dst := by
        simpa only [BitOracleTime.Machine.step, ask, ↓reduceIte, reply] using h
      have semantic := StackPhaseLink.code_aux (secondPhase A B.base)
        (fun _ _ e => Option.some.inj (Sum.inr.inj e)) (fun _ => rfl) (fun _ => [])
        (B.resume label reply) reg tapes
      change Step input output B oracle (secondImage A B c) = _
      show (if B.calls label then some (TM2.stepAux (StackPhaseLink.code (secondPhase A B.base)
        (B.resume label (oracle (((secondImage A B c).stk (.inr (some B.queryStack))).map B.queryAlphabet))))
        (secondImage A B c).var (secondImage A B c).stk) else _) = _
      simp only [reads, ask, ↓reduceIte]
      rw [← Option.some.inj source]
      exact congrArg some semantic

private theorem save_run (src : List (A.Γ A.k₁)) (scratch : List Bool) :
    RunsIn input output B oracle (bridge A B.base .save src scratch [])
      (bridge A B.base .restore [] ((src.map output).reverse ++ scratch) []) (src.length + 1) := by
  induction src generalizing scratch with
  | nil =>
    apply one
    rw [ordinary (label := .save) rfl rfl]
    exact save_last scratch
  | cons bit src ih =>
    have step : Step input output B oracle (bridge A B.base .save (bit :: src) scratch []) =
        some (bridge A B.base .save src (output bit :: scratch) []) := by
      rw [ordinary (label := .save) rfl rfl]
      exact save_step bit src scratch
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (src.length + 1)] using follow (one step) (ih (output bit :: scratch))

private theorem restore_run (src : List Bool) (dst : List (B.base.Γ B.base.k₀)) :
    RunsIn input output B oracle (bridge A B.base .restore [] src dst)
      (secondImage A B (initList B.base (src.reverse.map B.inputAlphabet.symm ++ dst))) (src.length + 1) := by
  induction src generalizing dst with
  | nil =>
    apply one
    rw [ordinary (label := .restore) rfl rfl]
    exact restore_last dst
  | cons bit src ih =>
    have step : Step input output B oracle (bridge A B.base .restore [] (bit :: src) dst) =
        some (bridge A B.base .restore [] src (B.inputAlphabet.symm bit :: dst)) := by
      rw [ordinary (label := .restore) rfl rfl]
      exact restore_step bit src dst
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append, List.length_cons, Nat.add_comm 1 (src.length + 1)] using
      follow (one step) (ih (B.inputAlphabet.symm bit :: dst))

private theorem run_bridge (word : List Bool) :
    RunsIn input output B oracle (bridge A B.base .save (word.map output.symm) [] [])
      (secondImage A B (initList B.base (word.map B.inputAlphabet.symm))) (2 * (word.length + 1)) := by
  have restored : (word.map output.symm).map output = word := by simp [List.map_map, Function.comp_def]
  have save := save_run (input := input) (output := output) (B := B) (oracle := oracle) (word.map output.symm) []
  simp only [restored, List.append_nil, List.length_map] at save
  have restore := restore_run (input := input) (output := output) (B := B) (oracle := oracle) word.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at restore
  rw [two_mul]
  exact follow save restore

noncomputable def finished (A : FinTM2) (B : BitOracleTime.Machine) (c : B.base.Cfg) :
    Cfg A B.base :=
  ⟨none, .inl A.initialState, (secondImage A B c).stk⟩

theorem finish_step (c : B.base.Cfg) (halted : c.l = none) :
    Step input output B oracle (secondImage A B c) = some (finished A B c) := by
  have label : (secondImage A B c).l = some .finish := by
    simp only [secondImage, StackPhaseLink.image, halted, Option.elim_none, secondPhase]
  rw [ordinary label rfl]
  change (secondImage A B c).l.elim none
    (fun l => some (TM2.stepAux (instructions A B.base output B.inputAlphabet l)
      (secondImage A B c).var (secondImage A B c).stk)) = _
  rw [label]
  rfl

open Polynomial in
/-- Preprocessing by a standard Boolean transducer preserves polynomial
oracle time, with the intermediate word's tape transfer included. -/
theorem polynomial_precompose {f g : List Bool → List Bool}
    (front : TM2ComputableInPolyTime id id f) (back : BitOracleTime.Machine)
    (language : List Bool → Prop) (time : Polynomial Nat)
    (back_run : BitOracleTime.ComputesIn back language time g) :
    BitOracleTime.ComputesIn (machine front.tm front.inputAlphabet front.outputAlphabet back) language
      (front.time + time.comp (sizeBound front) + C 2 * sizeBound front + C 4)
      (fun bits => g (f bits)) := by
  intro bits
  let oracle := BitOracleTime.characteristic language
  obtain ⟨target, computation, halted, out⟩ := back_run (f bits)
  let A := front.tm
  let B := back
  let data := bits.map front.inputAlphabet.symm
  let intermediate := (f bits).map front.outputAlphabet.symm
  have initial := map_timed_run (firstImage A B)
    (fun _ _ h => first_step (input := front.inputAlphabet) (output := front.outputAlphabet) (oracle := oracle) h)
    ⟨front.outputsFun bits⟩
  have bridgeStart : Step front.inputAlphabet front.outputAlphabet B oracle
      (firstImage A B (haltList A intermediate)) = some (bridge A B.base .save intermediate [] []) := by
    rw [ordinary (label := .begin) rfl rfl]
    exact bridge_start intermediate
  have dispatch := run_bridge (input := front.inputAlphabet) (output := front.outputAlphabet)
    (B := B) (oracle := oracle) (f bits)
  have after := map_timed_run (secondImage A B)
    (fun _ _ h => second_step (input := front.inputAlphabet) (output := front.outputAlphabet) h) computation
  have runs := follow (follow (follow (follow initial (one bridgeStart)) dispatch) after)
    (one (finish_step target halted))
  have start : firstImage A B (initList A data) =
      initList (machine A front.inputAlphabet front.outputAlphabet B).base data :=
    first_start (out := front.outputAlphabet) (inp := B.inputAlphabet) data
  have outputEq : ((finished A B target).stk (.inr (some B.base.k₁))).map B.outputAlphabet = g (f bits) :=
    (congrArg (fun tape => tape.map B.outputAlphabet) (second_stack target B.base.k₁)).trans out
  refine ⟨finished A B target, ?_, rfl, outputEq⟩
  obtain ⟨run⟩ := runs
  have length := output_length front bits
  have p : time.eval (f bits).length ≤ time.eval ((sizeBound front).eval bits.length) :=
    RawSATBatch.nat_polynomial_eval_monotone time length
  have clock : front.time.eval bits.length + 1 + 2 * ((f bits).length + 1) +
      time.eval (f bits).length + 1 ≤
      (front.time + time.comp (sizeBound front) + C 2 * sizeBound front + C 4).eval bits.length := by
    simp only [eval_add, eval_comp, eval_mul, eval_C]
    omega
  have execution : RunsIn front.inputAlphabet front.outputAlphabet B oracle
      (firstImage A B (initList A data)) (finished A B target)
      ((front.time + time.comp (sizeBound front) + C 2 * sizeBound front + C 4).eval bits.length) :=
    ⟨⟨run.toEvalsTo, run.steps_le_m.trans clock⟩⟩
  exact start ▸ execution

end NPOracle.BitOraclePrecompose
