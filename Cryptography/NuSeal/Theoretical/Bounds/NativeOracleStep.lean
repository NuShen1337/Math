import Theoretical.Bounds.NativeOracleTM
import Theoretical.Bounds.NativeOracleFormula

/-! A bounded Boolean-oracle step, with a guarded call and a decoded trace. -/
noncomputable section
namespace NuSeal.SequentialOracleTM

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Complexity Complexity.CircuitUnrolling EncodedOracleDAG NativeWork
open OracleTapeFormula.Formula FiniteRealLaw

variable {k : ℕ} (m : OracleTM k) (T : ℕ)
local notation "M" => localMachine m
local notation "W" => configWidth M T

def atomWire (a : ConfigAtom M T) : Fin W := configAtomEquiv M T a

def queryHead (x : Bits W) : ℕ :=
  ∑ i : Fin (T+1), if x (atomWire m T (.head (.work 0) i)) then i.val else 0

def decodeQuery (x : Bits W) : List Bool :=
  List.ofFn fun i : Fin (queryHead m T x - 1) =>
    if h : i.val+1 < T+2 then x (atomWire m T (.cell (.work 0) ⟨i.val+1,h⟩ .one)) else false

theorem queryHead_encode (c : OracleCfg k m.Q) (h : c.query.head < T) :
    queryHead m T (encode m T c) = c.query.head := by
  unfold queryHead
  let j : Fin (T+1) := ⟨c.query.head, by omega⟩
  rw [Finset.sum_eq_single j]
  · simp [atomWire, encode_atom, ConfigAtom.value, TapeSlot.get, asCfg, j]
  · intro i _ hi
    have hn : c.query.head ≠ i.val := by
      intro hEq
      exact hi (Fin.ext hEq.symm)
    simp [atomWire, encode_atom, ConfigAtom.value, TapeSlot.get, asCfg, hn]
  · simp

theorem decodeQuery_encode (c : OracleCfg k m.Q) (h : c.query.head < T) :
    decodeQuery m T (encode m T c) = c.query.oracleQuery := by
  unfold decodeQuery Tape.oracleQuery
  rw [queryHead_encode m T c h]
  apply congrArg List.ofFn
  funext i
  have hi := i.isLt
  have hb : i.val+1 < T+2 := by omega
  simp only [dite_eq_left hb, atomWire, encode_atom, ConfigAtom.value, TapeSlot.get,
    asCfg, Fin.cons_zero]
  cases c.query.cells (i.val+1) <;> rfl

abbrev signature : Signature := ⟨Unit, inferInstance, fun _ => W, fun _ => 1⟩

def oracleSem (o : BooleanOracle) : Semantics (signature m T) :=
  fun _ x => FiniteRealLaw.pure (fun _ => o (decodeQuery m T x))

def decodedTrace (events : List (Event (signature m T))) : List (List Bool) :=
  events.map fun e => decodeQuery m T e.2

def isQuery (q : m.Q) : Bool := decide (q ≠ m.qhalt) && (m.queryTransition q).isSome

def sourceQuery (c : OracleCfg k m.Q) : List (List Bool) :=
  if isQuery m c.state then [c.query.oracleQuery] else []

def next (o : BooleanOracle) (c : OracleCfg k m.Q) : OracleCfg k m.Q :=
  (m.step o c).getD c

private def advanceState (q : m.Q) (b : Bool) : m.Q :=
  match m.queryTransition q with
  | none => q
  | some (y,n) => if b then y else n

private theorem stateList_eval {n : ℕ} (w : Fin W → Fin n) (p : m.Q → Bool)
    (c : OracleCfg k m.Q) (x : Bits n) (hx : x ∘ w = encode m T c) :
    (someTrue ((Finset.univ : Finset m.Q).toList.map fun q =>
      if p q then wire (w (atomWire m T (.state q))) else constant false)).eval x =
      p c.state := by
  have hq (q : m.Q) : x (w (atomWire m T (.state q))) = decide (c.state = q) := by
    have he := congrFun hx (atomWire m T (.state q))
    rw [Function.comp_apply, atomWire, encode_atom] at he
    change _ = @decide (c.state = q) _ at he
    exact he.trans (congrArg (fun d => @decide (c.state = q) d) (Subsingleton.elim _ _))
  cases hp : p c.state
  · apply Bool.eq_false_iff.mpr
    intro h
    simp only [someTrue_eval, List.any_eq_true, List.mem_map] at h
    obtain ⟨f,⟨q,_,rfl⟩,hf⟩ := h
    by_cases he : c.state = q
    · subst q
      simp [hp] at hf
    · cases hq' : p q <;> simp [hq', hq q, he] at hf
  · simp only [someTrue_eval, List.any_eq_true, List.mem_map]
    refine ⟨_,⟨c.state, by simp,rfl⟩,?_⟩
    simp [hp,hq c.state]

private def stateList {n : ℕ} (w : Fin W → Fin n) (p : m.Q → Bool) :
    OracleTapeFormula.Formula n :=
  someTrue ((Finset.univ : Finset m.Q).toList.map fun q =>
    if p q then wire (w (atomWire m T (.state q))) else constant false)

private theorem stateList_size {n : ℕ} (w : Fin W → Fin n) (p : m.Q → Bool) :
    (stateList m T w p).raw.size ≤ 2*Fintype.card m.Q+1 := by
  unfold stateList
  refine (someTrue_size _ 1 ?_).trans_eq (by simp)
  intro f hf
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hf
  split <;> simp

private instance width_neZero : NeZero W :=
  ⟨by
    unfold configWidth
    have h : 0 < (k+1+2)*(T+1) := by positivity
    omega⟩

private def guardNand : NandArithmetic.Circuit W 1 :=
  circuit (fun _ => stateList m T id (isQuery m))

private def prepare : Circuit (signature m T) W (W+1) :=
  (Circuit.ofNand (guardNand m T)).keepInput

private def call : Circuit (signature m T) (W+1) (((W+1)+1)) :=
  ⟨((W+1)+1), .oracle (.inputs (W+1)) () (Fin.castAdd 1) (Fin.last W), id⟩

private def keepLocal : Circuit (signature m T) (((W+1)+1)) ((((W+1)+1))+W) :=
  ((Circuit.select (σ := signature m T) (Fin.castAdd 1)).comp
    (Circuit.ofNand (localNand M T))).keepInput

private def oldWire : Fin W → Fin ((((W+1)+1))+W) := fun i =>
  (i.castAdd 1 |>.castAdd 1).castAdd W

private def guardWire : Fin ((((W+1)+1))+W) := ((Fin.last W).castAdd 1).castAdd W

private def answerWire : Fin ((((W+1)+1))+W) := (Fin.last (W+1)).castAdd W

private def newAtom (a : ConfigAtom M T) : OracleTapeFormula.Formula ((((W+1)+1))+W) :=
  match a with
  | .state q =>
      select (wire (answerWire m T))
        (stateList m T (oldWire m T) (fun s => @decide (advanceState m s true = q) (m.decEq _ _)))
        (stateList m T (oldWire m T) (fun s => @decide (advanceState m s false = q) (m.decEq _ _)))
  | .head t i => wire (oldWire m T (atomWire m T (.head t i)))
  | .cell t i b => wire (oldWire m T (atomWire m T (.cell t i b)))

private def postFormula (i : Fin W) : OracleTapeFormula.Formula ((((W+1)+1))+W) :=
  select (wire (guardWire m T))
    (newAtom m T ((configAtomEquiv M T).symm i))
    (wire (Fin.natAdd (((W+1)+1)) i))

private def finish : Circuit (signature m T) ((((W+1)+1))+W) W :=
  Circuit.ofNand (circuit (postFormula m T))

def transition : Circuit (signature m T) W W :=
  (prepare m T).comp ((call m T).comp ((keepLocal m T).comp (finish m T)))

theorem local_next (o : BooleanOracle) (c : OracleCfg k m.Q) (b : Bool)
    (h : isQuery m c.state = false) :
    choiceStep M b (asCfg m c) = asCfg m (next m o c) := by
  by_cases hh : c.state = m.qhalt
  · simp [next, OracleTM.step, hh, choiceStep, NTM.trace, localMachine, asCfg]
  · have hq : m.queryTransition c.state = none := by
      cases hcase : m.queryTransition c.state <;> simp_all [isQuery]
    cases hs : m.step o c with
    | none => exact False.elim (hh (OracleTM.step_eq_none_iff_halted.mp hs))
    | some d =>
      simpa [next,hs] using local_agrees m o c d hq hs b

private theorem query_next (o : BooleanOracle) (c : OracleCfg k m.Q)
    (h : isQuery m c.state = true) :
    next m o c = { c with state := advanceState m c.state (o c.query.oracleQuery) } := by
  simp only [isQuery, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold next OracleTM.step advanceState
  rw [ite_eq_right h.1]
  cases he : m.queryTransition c.state with
  | none => simp [he] at h
  | some s => cases s; rfl

theorem observe_output {σ : Signature} (sem : Semantics σ) {n b : ℕ}
    (p : Circuit σ n b) (x : Bits n) (test : Bits b → ℝ) :
    observeCircuit sem p x (fun y _ => test y) = (p.eval sem x).expect test := by
  rw [← Circuit.execute_outputLaw]
  simp only [observeCircuit, Program.observe, Circuit.execute,
    KernelExecutionCore.Execution.outputLaw, KernelExecutionCore.Execution.map]
  rw [expect_map]
  rfl

theorem observe_ofNand {σ : Signature} (sem : Semantics σ) {n b : ℕ}
    (p : NandArithmetic.Circuit n b) (x : Bits n) (test : Bits b → List (Event σ) → ℝ) :
    observeCircuit sem (Circuit.ofNand p) x test = test (p.eval x) [] := by
  calc
    _ = observeCircuit sem (Circuit.ofNand p) x (fun y _ => test y []) := by
      unfold observeCircuit Program.observe
      apply expect_congr
      intro s
      change test _ ((Program.ofNand p.program).execute sem x |>.events s) = test _ []
      rw [Program.execute_ofNand_events sem p.program x s]
    _ = _ := by rw [observe_output, Circuit.eval_ofNand, expect_pure]

private theorem observe_keepInput {σ : Signature} (sem : Semantics σ) {n b : ℕ}
    (p : Circuit σ n b) (x : Bits n) (test : Bits (n+b) → List (Event σ) → ℝ) :
    observeCircuit sem p.keepInput x test =
      observeCircuit sem p x (fun y es => test (Fin.append x y) es) := by
  unfold observeCircuit Program.observe
  apply expect_congr
  intro s
  change test ((p.keepInput.execute sem x).output s) ((p.program.execute sem x).events s) =
    test (Fin.append x ((p.execute sem x).output s)) ((p.program.execute sem x).events s)
  exact congrArg (fun y => test y ((p.program.execute sem x).events s))
    (Circuit.execute_keepInput_output sem p x s)

private theorem observe_prepare (o : BooleanOracle) (c : OracleCfg k m.Q)
    (test : Bits (W+1) → List (Event (signature m T)) → ℝ) :
    observeCircuit (oracleSem m T o) (prepare m T) (encode m T c) test =
      test (Fin.append (encode m T c) (fun _ : Fin 1 => isQuery m c.state)) [] := by
  rw [prepare, observe_keepInput, observe_ofNand]
  simp only [guardNand, circuit_eval, stateList]
  rw [stateList_eval m T id (isQuery m) c _ (Function.comp_id _)]

private def pack (x : Bits W) (g : Bool) : Bits (W+1) :=
  Fin.append x (fun _ : Fin 1 => g)

private def attach (x : Bits W) (g b : Bool) : Bits (((W+1)+1)) :=
  appendBit (pack m T x g) b

theorem append_single {n : ℕ} (x : Bits n) (b : Bool) :
    Fin.append x (fun _ : Fin 1 => b) = appendBit x b := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact (appendBit_old x b j).symm
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [Fin.append_right]
    exact (appendBit_new x b).symm

private theorem observe_call (o : BooleanOracle) (x : Bits W) (g : Bool)
    (test : Bits (((W+1)+1)) → List (Event (signature m T)) → ℝ) :
    observeCircuit (oracleSem m T o) (call m T) (pack m T x g) test =
      test (attach m T x g (g && o (decodeQuery m T x))) (if g then [⟨(),x⟩] else []) := by
  have h : pack m T x g (Fin.last W) = g :=
    Fin.append_right x (fun _ : Fin 1 => g) 0
  have hx : (fun i => pack m T x g (i.castAdd 1)) = x := by
    funext i
    exact Fin.append_left _ _ i
  change (Program.oracle (σ := signature m T) (.inputs (W+1)) () (Fin.castAdd 1)
    (Fin.last W)).observe (oracleSem m T o) (pack m T x g) (fun y es => test y es) = _
  rw [Program.observe_oracle, Program.observe_inputs, h, hx]
  cases g <;> simp [attach, oracleSem, append_single]

private theorem observe_select {σ : Signature} (sem : Semantics σ) {n b : ℕ}
    (f : Fin b → Fin n) (x : Bits n) (test : Bits b → List (Event σ) → ℝ) :
    observeCircuit sem (Circuit.select f) x test = test (x ∘ f) [] :=
  Program.observe_inputs sem x _

private theorem observe_local (o : BooleanOracle) (c : OracleCfg k m.Q)
    (heads : HeadsLt T (asCfg m c)) (g b : Bool)
    (test : Bits ((((W+1)+1))+W) → List (Event (signature m T)) → ℝ) :
    observeCircuit (oracleSem m T o) (keepLocal m T) (attach m T (encode m T c) g b) test =
      test (Fin.append (attach m T (encode m T c) g b)
        (fun i => ((configAtomEquiv M T).symm i).value (choiceStep M g (asCfg m c)))) [] := by
  rw [keepLocal, observe_keepInput, observeCircuit_comp, observe_select, observe_ofNand]
  simp only [List.nil_append]
  have h : attach m T (encode m T c) g b ∘ Fin.castAdd 1 =
      pack m T (encode m T c) g := by
    funext i
    exact appendBit_old _ _ i
  rw [h]
  exact congrArg (fun y => test (Fin.append (attach m T (encode m T c) g b) y) [])
    (localNand_eval M T (asCfg m c) heads g)

private theorem finish_eval (o : BooleanOracle) (c : OracleCfg k m.Q)
    (test : Bits W → List (Event (signature m T)) → ℝ) :
    observeCircuit (oracleSem m T o) (finish m T)
      (Fin.append (attach m T (encode m T c) (isQuery m c.state)
        (isQuery m c.state && o c.query.oracleQuery))
        (fun i => ((configAtomEquiv M T).symm i).value
          (choiceStep M (isQuery m c.state) (asCfg m c)))) test =
      test (encode m T (next m o c)) [] := by
  rw [finish, observe_ofNand, circuit_eval]
  congr 1
  funext i
  let a := (configAtomEquiv M T).symm i
  let g := isQuery m c.state
  let b := g && o c.query.oracleQuery
  let x := Fin.append (attach m T (encode m T c) g b)
    (fun i => ((configAtomEquiv M T).symm i).value (choiceStep M g (asCfg m c)))
  have hw : x ∘ oldWire m T = encode m T c := by
    funext j
    change Fin.append (attach m T (encode m T c) g b) _
      (((j.castAdd 1).castAdd 1).castAdd W) = _
    rw [Fin.append_left]
    change appendBit (pack m T (encode m T c) g) b (j.castAdd 1).castSucc = _
    rw [appendBit_old]
    exact Fin.append_left _ _ j
  have hg : x (guardWire m T) = g := by
    simp only [x, guardWire, Fin.append_left]
    show appendBit (pack m T (encode m T c) g) b (Fin.last W).castSucc = g
    rw [appendBit_old]
    exact Fin.append_right _ _ (0 : Fin 1)
  have hb : x (answerWire m T) = b := by
    simp only [x, answerWire, attach, Fin.append_left, appendBit_new]
  change (postFormula m T i).eval x = a.value (asCfg m (next m o c))
  simp only [postFormula, select_eval, wire_eval, hg]
  cases h : g
  · simp only [Bool.false_eq_true, ite_false, x, Fin.append_right]
    rw [local_next m o c g h]
  · simp only [ite_true]
    rw [query_next m o c h]
    change (newAtom m T a).eval x = _
    have hb' : b = o c.query.oracleQuery := by simp [b, h]
    cases a with
    | state q =>
      simp only [newAtom, select_eval, wire_eval, hb, hb', stateList,
        stateList_eval m T (oldWire m T) _ c x hw, ConfigAtom.value, asCfg]
      cases o c.query.oracleQuery <;> rfl
    | head t j =>
      simp only [newAtom, wire_eval]
      exact (congrFun hw _).trans (encode_atom m T c _)
    | cell t j sym =>
      simp only [newAtom, wire_eval]
      exact (congrFun hw _).trans (encode_atom m T c _)

/-- The concrete gate-and-oracle step preserves the entire bounded machine
configuration and the exact query event (including skipped calls at halt). -/
theorem observe_transition (o : BooleanOracle) (c : OracleCfg k m.Q)
    (heads : HeadsLt T (asCfg m c)) (test : Bits W → List (Event (signature m T)) → ℝ) :
    observeCircuit (oracleSem m T o) (transition m T) (encode m T c) test =
      test (encode m T (next m o c)) (if isQuery m c.state then [⟨(),encode m T c⟩] else []) := by
  unfold transition
  simp only [observeCircuit_comp]
  rw [observe_prepare]
  change observeCircuit (oracleSem m T o) (call m T) (pack m T (encode m T c) (isQuery m c.state)) _ = _
  rw [observe_call]
  have h : c.query.head < T := by
    simpa [TapeSlot.get, asCfg] using heads (.work 0)
  rw [decodeQuery_encode m T c h, observe_local m T o c heads]
  simp only [List.nil_append]
  rw [finish_eval, List.append_nil]

/-- The packet in the guarded-call trace decodes to exactly the source query. -/
theorem observe_transition_decoded (o : BooleanOracle) (c : OracleCfg k m.Q)
    (heads : HeadsLt T (asCfg m c)) (test : Bits W → List (List Bool) → ℝ) :
    observeCircuit (oracleSem m T o) (transition m T) (encode m T c)
      (fun y es => test y (decodedTrace m T es)) =
      test (encode m T (next m o c)) (sourceQuery m c) := by
  have h : c.query.head < T := by simpa [TapeSlot.get, asCfg] using heads (.work 0)
  rw [observe_transition m T o c heads]
  cases hq : isQuery m c.state <;> simp [sourceQuery, decodedTrace, hq, decodeQuery_encode m T c h]

def stateWidthBound : ℕ := 2*Fintype.card m.Q+1

private theorem newAtom_size (a : ConfigAtom M T) :
    (newAtom m T a).raw.size ≤ 6+2*stateWidthBound m := by
  cases a with
  | state q =>
    simp only [newAtom, select_size, wire_size]
    have h₁ := stateList_size m T (oldWire m T)
      (fun s => @decide (advanceState m s true = q) (m.decEq _ _))
    have h₂ := stateList_size m T (oldWire m T)
      (fun s => @decide (advanceState m s false = q) (m.decEq _ _))
    unfold stateWidthBound
    omega
  | head t i => simp only [newAtom, wire_size]; omega
  | cell t i b => simp only [newAtom, wire_size]; omega

theorem sites_ofNand {σ : Signature} {n b : ℕ} (p : NandArithmetic.Circuit n b) :
    sites (Circuit.ofNand (σ := σ) p) = p.gates := by
  simp [sites,Circuit.ofNand,NandArithmetic.Circuit.gates]

private theorem sites_keepInput {σ : Signature} {n b : ℕ} (p : Circuit σ n b) :
    sites p.keepInput = sites p := rfl

private theorem sites_select {σ : Signature} {n b : ℕ} (f : Fin b → Fin n) :
    sites (Circuit.select (σ := σ) f) = 0 := rfl

/-- Every clock step uses one guarded site and at most a quadratic number
of Boolean gates, with constants depending only on the finite transition table. -/
theorem transition_sites :
    sites (transition m T) ≤ 4*(stateWidthBound m+1)+1+
      4*stepSizeCoeff M*(T+2)^2 + 4*(W*(14+2*stateWidthBound m)) := by
  have h₁ := circuit_gates_le (fun _ : Fin 1 => stateList m T id (isQuery m))
    (stateWidthBound m) (fun _ => stateList_size m T id (isQuery m))
  have h₂ := circuit_gates_le (postFormula m T) (13+2*stateWidthBound m) (by
    intro i
    have ha := newAtom_size m T ((configAtomEquiv M T).symm i)
    simp only [postFormula, select_size, wire_size]
    omega)
  have h₃ := localNand_gates M T
  have e₁ : sites (prepare m T) = (guardNand m T).gates := by
    rw [prepare,sites_keepInput,sites_ofNand]
  have e₂ : sites (call m T) = 1 := rfl
  have e₃ : sites (keepLocal m T) = (localNand M T).gates := by
    rw [keepLocal,sites_keepInput,sites_comp,sites_select,sites_ofNand,Nat.zero_add]
  have e₄ : sites (finish m T) = (circuit (postFormula m T)).gates :=
    sites_ofNand _
  simp only [transition,sites_comp,e₁,e₂,e₃,e₄]
  change (guardNand m T).gates ≤ 4*(1*(stateWidthBound m+1)) at h₁
  rw [Nat.one_mul] at h₁
  have h₂' : (circuit (postFormula m T)).gates ≤ 4*(W*(14+2*stateWidthBound m)) := by
    simpa only [show 13+2*stateWidthBound m+1 = 14+2*stateWidthBound m by omega] using h₂
  omega

end NuSeal.SequentialOracleTM
