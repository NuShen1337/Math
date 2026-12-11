import Theoretical.Bounds.NativeOracleStep
import Complexitylib.Circuits.Unrolling.Internal.Initialization

/-! Unroll a sequential Boolean-oracle machine for an arbitrary finite clock.
The output port reads the first requested cells after the left marker. -/
noncomputable section
namespace NuSeal.SequentialOracleTM

set_option backward.isDefEq.respectTransparency false

open Complexity Complexity.CircuitUnrolling EncodedOracleDAG NativeWork FiniteRealLaw
open Exploration.ComplexityRawToNand

variable {k : ℕ} (m : OracleTM k) (T : ℕ)
local notation "M" => localMachine m
local notation "W" => configWidth M T

def run (o : BooleanOracle) (c : OracleCfg k m.Q) : ℕ → OracleCfg k m.Q
  | 0 => c
  | t+1 => next m o (run o c t)

private theorem run_succ_head (o : BooleanOracle) (c : OracleCfg k m.Q) (t : ℕ) :
    run m o c (t+1) = run m o (next m o c) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change next m o (run m o c (t+1)) = next m o (run m o (next m o c) t)
    rw [ih]

/-- Clocked execution agrees with the library's exact-time relation. -/
theorem run_of_reachesIn {o : BooleanOracle} {t : ℕ} {c d : OracleCfg k m.Q}
    (h : m.reachesIn o t c d) : run m o c t = d := by
  induction h with
  | zero => rfl
  | step hstep _ ih =>
    rw [run_succ_head, next, hstep]
    exact ih

def trace (o : BooleanOracle) (c : OracleCfg k m.Q) : ℕ → List (List Bool)
  | 0 => []
  | t+1 => trace o c t ++ sourceQuery m (run m o c t)

theorem next_head_le (o : BooleanOracle) (c : OracleCfg k m.Q) (s : TapeSlot (k+1)) :
    (s.get (asCfg m (next m o c))).head ≤ (s.get (asCfg m c)).head+1 := by
  by_cases h : c.state = m.qhalt
  · simp [next, OracleTM.step, h]
  · unfold next OracleTM.step
    rw [ite_eq_right h]
    split
    · rename_i a b _
      change (s.get (asCfg m {c with state := if o c.query.oracleQuery then a else b})).head ≤ _
      cases s <;> exact Nat.le_succ _
    · cases s with
      | input =>
        change (c.input.move _).head ≤ c.input.head+1
        exact Tape.head_move_le _ _
      | output =>
        change (c.output.writeAndMove _ _).head ≤ c.output.head+1
        exact Tape.head_writeAndMove_le _ _ _
      | work i =>
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [asCfg,TapeSlot.get] using Tape.head_writeAndMove_le c.query
            (m.localTransition c.state c.input.read c.query.read (fun j => (c.work j).read) c.output.read).queryWrite.toΓ
            (m.localTransition c.state c.input.read c.query.read (fun j => (c.work j).read) c.output.read).queryDir
        · simpa [asCfg,TapeSlot.get] using Tape.head_writeAndMove_le (c.work j)
            ((m.localTransition c.state c.input.read c.query.read (fun j => (c.work j).read) c.output.read).workWrites j).toΓ
            ((m.localTransition c.state c.input.read c.query.read (fun j => (c.work j).read) c.output.read).workDirs j)

theorem heads_run (o : BooleanOracle) (input : List Bool) (t : ℕ)
    (s : TapeSlot (k+1)) :
    (s.get (asCfg m (run m o (m.initCfg input) t))).head ≤ t := by
  induction t with
  | zero =>
    cases s with
    | input => rfl
    | output => rfl
    | work i => refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  | succ t ih =>
    exact (next_head_le m o _ s).trans (Nat.succ_le_succ ih)

private def inputLayout (n : ℕ) : InputWires T n (n+1) :=
  ⟨fun _ => Fin.last n, Fin.castAdd 1⟩

private theorem init_wf (n : ℕ) :
    (initFragment M T n (n+1) (inputLayout T n)).TopologicallyWellFormed (n+1) :=
  initFragment_topologicallyWellFormed_internal M T n (n+1) (inputLayout T n)

private def initWire (n : ℕ) (i : Fin W) :
    Fin ((n+1)+(initFragment M T n (n+1) (inputLayout T n)).length) :=
  ⟨n+1+i.val, by
    rw [length_initFragment_internal]
    have hi := i.isLt
    omega⟩

private def initNand (n : ℕ) : NandArithmetic.Circuit (n+1) W :=
  compileOutputs (n+1) (initFragment M T n (n+1) (inputLayout T n))
    (init_wf m T n) (initWire m T n)

private theorem initNand_gates (n : ℕ) : (initNand m T n).gates ≤ 4*W := by
  have h := gates_compileOutputs_le (n+1)
    (initFragment M T n (n+1) (inputLayout T n)) (init_wf m T n) (initWire m T n)
  rw [length_initFragment_internal] at h
  exact h

private theorem init_agrees (input : List Bool) :
    (M).initCfg input = asCfg m (m.initCfg input) := by
  change Cfg.init m.qstart input = _
  unfold Cfg.init asCfg
  congr 1
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private theorem initNand_eval {n : ℕ} (x : Bits n) :
    (initNand m T n).eval (appendBit x false) =
      encode m T (m.initCfg (List.ofFn x)) := by
  let z := appendBit x false
  have hx (i : Fin n) : (Array.ofFn z)[((inputLayout T n).data i).val]? = some (x i) := by
    have hi : i.val < n+1 := by have h := i.isLt; omega
    simp only [inputLayout, Array.getElem?_ofFn, Fin.val_castAdd, dite_eq_left hi]
    exact congrArg some (appendBit_old x false i)
  let x' : BitString n := x
  obtain ⟨out,he,_,_,hc⟩ := evalAux?_initFragment_internal M T n (n+1) (inputLayout T n)
    (by simp : (Array.ofFn z).size = n+1) x' hx
  funext i
  let a := (configAtomEquiv M T).symm i
  have hi : configIndex M T a = i.val := by
    rw [← configAtomEquiv_apply_val, Equiv.apply_symm_apply]
  have hs := eval_compileOutputs (n+1) (initFragment M T n (n+1) (inputLayout T n))
    (init_wf m T n) (initWire m T n) z i
  rw [he] at hs
  have ha := hc a
  rw [show x'.toList = List.ofFn x by rfl, init_agrees m] at ha
  simp only [configWire,hi] at ha
  exact Option.some.inj (hs.symm.trans ha)

def setup {σ : Signature} (n : ℕ) : Circuit σ n W :=
  (⟨n+1, .const (.inputs n) false, id⟩ : Circuit σ n (n+1)).comp
    (Circuit.ofNand (initNand m T n))

theorem setup_sites {σ : Signature} (n : ℕ) : sites (setup (σ := σ) m T n) ≤ 1+4*W := by
  rw [setup, sites_comp]
  simpa [sites, Circuit.ofNand, Program.constants, Program.gates, Program.calls, NandArithmetic.Circuit.gates]
    using Nat.add_le_add_left (initNand_gates m T n) 1

theorem setup_observe {σ : Signature} (sem : Semantics σ) {n : ℕ} (x : Bits n)
    (test : Bits W → List (Event σ) → ℝ) :
    observeCircuit sem (setup m T n) x test =
      test (encode m T (m.initCfg (List.ofFn x))) [] := by
  rw [setup, observeCircuit_comp]
  simp only [observeCircuit, Program.observe_const, Program.observe_inputs, Function.comp_id, List.nil_append]
  change observeCircuit sem (Circuit.ofNand (initNand m T n)) _ _ = _
  rw [observe_ofNand, initNand_eval]

/-- The requested output port, read as a fixed-length Boolean word. -/
def outputBits (c : OracleCfg k m.Q) (n : ℕ) : Bits n :=
  fun i => decide (c.output.cells (i.val+1) = Γ.one)

def horizon (ticks output : ℕ) := ticks+output+1

def stage (n output ticks : ℕ) :
    ClockedOracleStage (signature m (horizon ticks output)) n output where
  tapeWidth := configWidth M (horizon ticks output)
  setup := setup m (horizon ticks output) n
  transition := transition m (horizon ticks output)
  read i := atomWire m (horizon ticks output) (.cell .output ⟨i.val+1, by
    have hi := i.isLt
    unfold horizon
    omega⟩ .one)
  ticks := ticks

theorem observeSteps_simulation {σ : Signature} {n out : ℕ} {α : Type}
    (s : ClockedOracleStage σ n out) (sem : Semantics σ)
    (label : Event σ → α) (words : ℕ → Bits s.tapeWidth)
    (history emitted : ℕ → List α) (empty : history 0 = [])
    (concat : ∀ i, history (i+1) = history i ++ emitted i)
    (stop : ℕ)
    (step : ∀ i < stop, ∀ f : Bits s.tapeWidth → List α → ℝ,
      observeCircuit sem s.transition (words i) (fun y es => f y (es.map label)) =
        f (words (i+1)) (emitted i))
    (test : Bits s.tapeWidth → List α → ℝ) :
    s.observeSteps sem stop (words 0) (fun y es => test y (es.map label)) =
      test (words stop) (history stop) := by
  induction stop generalizing test with
  | zero => rw [ClockedOracleStage.observeSteps, empty]; rfl
  | succ i ih =>
    rw [ClockedOracleStage.observeSteps, concat]
    simp only [List.map_append]
    let tail (x : Bits s.tapeWidth) (prior : List α) :=
      observeCircuit sem s.transition x (fun y es => test y (prior ++ es.map label))
    change s.observeSteps sem i (words 0) (fun x es => tail x (es.map label)) = _
    rw [ih (fun j hj => step j (Nat.lt_succ_of_lt hj)) tail]
    exact step i (Nat.lt_succ_self _) (fun y es => test y (history i ++ es))

private theorem stage_steps_observe (o : BooleanOracle) {n output ticks : ℕ}
    (x : Bits n) (test : Bits (stage m n output ticks).tapeWidth → List (List Bool) → ℝ) :
    let T := horizon ticks output
    let c := m.initCfg (List.ofFn x)
    (stage m n output ticks).observeSteps (oracleSem m T o) ticks (encode m T c)
      (fun y es => test y (decodedTrace m T es)) =
      test (encode m T (run m o c ticks)) (trace m o c ticks) := by
  let T := horizon ticks output
  let c := m.initCfg (List.ofFn x)
  let s := stage m n output ticks
  exact observeSteps_simulation s (oracleSem m T o) (fun e => decodeQuery m T e.2)
    (fun i => encode m T (run m o c i)) (trace m o c)
    (fun i => sourceQuery m (run m o c i)) rfl (fun _ => rfl) ticks (by
      intro i hi f
      have hs : HeadsLt T (asCfg m (run m o c i)) := by
        intro t
        have h : (t.get (asCfg m (run m o c i))).head ≤ i := heads_run m o (List.ofFn x) i t
        change _ < ticks+output+1
        omega
      exact observe_transition_decoded m T o (run m o c i) hs f) test

set_option maxHeartbeats 500000 in
/-- For every Boolean oracle and every finite clock, the output port and the
ordered variable-length queries agree jointly with the source execution. -/
theorem compile_observe (o : BooleanOracle) {n output ticks : ℕ} (x : Bits n)
    (test : Bits output → List (List Bool) → ℝ) :
    let s := stage m n output ticks
    let T := horizon ticks output
    observeCircuit (oracleSem m T o) s.compile x (fun y es => test y (decodedTrace m T es)) =
      test (outputBits m (run m o (m.initCfg (List.ofFn x)) ticks) output)
        (trace m o (m.initCfg (List.ofFn x)) ticks) := by
  dsimp only
  unfold observeCircuit
  rw [ClockedOracleStage.compile_observe (stage m n output ticks)
    (oracleSem m (horizon ticks output) o) x (fun y es => test y (decodedTrace m _ es))]
  rw [show (stage m n output ticks).setup = setup m (horizon ticks output) n from rfl, setup_observe]
  simp only [List.nil_append]
  change (stage m n output ticks).observeSteps _ ticks _ _ = _
  let s := stage m n output ticks
  let T := horizon ticks output
  let c := m.initCfg (List.ofFn x)
  change s.observeSteps (oracleSem m T o) ticks (encode m T c)
    (fun y es => test (y ∘ s.read) (decodedTrace m T es)) = _
  rw [stage_steps_observe m o x (fun y qs => test (y ∘ s.read) qs)]
  congr 1
  funext i
  change encode m _ _ (atomWire m _ _) = _
  rw [atomWire,encode_atom]
  rfl

theorem compile_eval (o : BooleanOracle) {n output ticks : ℕ} (x : Bits n) :
    (stage m n output ticks).compile.eval (oracleSem m (horizon ticks output) o) x =
      pure (outputBits m (run m o (m.initCfg (List.ofFn x)) ticks) output) := by
  apply FiniteRealLaw.eq_of_expect_eq
  intro test
  rw [← observe_output, expect_pure]
  exact compile_observe m o x (fun y _ => test y)

def widthCoefficient : ℕ := Fintype.card m.Q+5*(k+3)

def chargeCoefficient : ℕ :=
  5*widthCoefficient m + 4*(stateWidthBound m+1)+3 +
    4*stepSizeCoeff M + 4*(widthCoefficient m*(14+2*stateWidthBound m))

/-- A single polynomial, fixed by the source transition table, bounds
the entire stage charge including initialization and one guarded step. -/
theorem stage_charge (n output ticks : ℕ) :
    (stage m n output ticks).charge ≤ chargeCoefficient m * (ticks+output+3)^2 := by
  let T := horizon ticks output
  let E := (T+2)^2
  let A := widthCoefficient m
  let B := stateWidthBound m
  have hw : configWidth M T ≤ A*(T+2) := configWidth_le M T
  have ht : T+2 ≤ E := by
    dsimp [E]
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hw' := hw.trans (Nat.mul_le_mul_left A ht)
  have h₀ := setup_sites (σ := signature m T) m T n
  have h₁ : sites (transition m T) ≤ 4*(B+1)+1+4*stepSizeCoeff M*E+
      4*((configWidth M T)*(14+2*B)) := transition_sites m T
  have h₂ := Nat.mul_le_mul_left 4 hw'
  have h₃ := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (14+2*B) hw')
  have h₄ : ticks ≤ E := by
    have h : ticks ≤ T+2 := by dsimp [T,horizon]; omega
    exact h.trans ht
  have hunit : 1 ≤ E := le_trans (by omega : 1 ≤ T+2) ht
  have h₅ := Nat.mul_le_mul_left (4*(B+1)+2) hunit
  change configWidth M T + sites (setup m T n) + sites (transition m T) + ticks ≤ _
  change _ ≤ chargeCoefficient m * E
  change _ ≤ (5*A+4*(B+1)+3+4*stepSizeCoeff M+4*(A*(14+2*B)))*E
  have htransport : 4*(A*E*(14+2*B)) = 4*(A*(14+2*B))*E := by ring
  rw [htransport] at h₃
  simp only [Nat.mul_one] at h₅
  have hrearrange :
      (5*A+4*(B+1)+3+4*stepSizeCoeff M+4*(A*(14+2*B)))*E =
        A*E + 4*(A*E) + (4*(B+1)+2)*E + 4*stepSizeCoeff M*E +
        4*(A*(14+2*B))*E + E := by ring
  rw [hrearrange]
  omega

/-- The emitted straight-line circuit uses at most a cubic number of sites
in the total clock and output width, for the fixed transition table. -/
theorem compile_sites (n output ticks : ℕ) :
    sites (stage m n output ticks).compile ≤ chargeCoefficient m * (ticks+output+3)^3 := by
  let s := stage m n output ticks
  let R := ticks+output+3
  have h : s.charge ≤ chargeCoefficient m * R^2 := stage_charge m n output ticks
  have hp : sites s.setup + s.ticks * sites s.transition ≤ R * s.charge := by
    have hs : s.ticks ≤ R := by change ticks ≤ ticks+output+3; omega
    have hr : 1 ≤ R := by dsimp [R]; omega
    have ha := Nat.mul_le_mul_right (sites s.setup) hr
    have hb := Nat.mul_le_mul_right (sites s.transition) hs
    simp only [Nat.one_mul] at ha
    unfold ClockedOracleStage.charge
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    omega
  change sites s.compile ≤ chargeCoefficient m * R^3
  rw [ClockedOracleStage.compile_sites s]
  apply hp.trans
  calc
    R * s.charge ≤ R * (chargeCoefficient m * R^2) := Nat.mul_le_mul_left R h
    _ = _ := by ring


end NuSeal.SequentialOracleTM
