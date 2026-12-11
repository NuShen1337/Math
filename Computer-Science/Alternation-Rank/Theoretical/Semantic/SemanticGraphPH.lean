import Theoretical.Semantic.SemanticGraphCircuitTM
import Theoretical.Hierarchy.Toda.TodaSecondLevel
import Theoretical.Hierarchy.Advice.UniformTwoPadded
import Theoretical.Hierarchy.Toda.TodaThreeBlocks
import Theoretical.Hierarchy.Toda.TodaGateWriter
import Theoretical.Hierarchy.Toda.TodaVoteSharp
import Theoretical.Hierarchy.Toda.TodaCircuitWord
import Theoretical.Hierarchy.Advice.ParityBatchOneQuery
import Theoretical.Machines.BitOracle.BitOracleReplayTM
import Theoretical.Machines.BitOracle.BitOracleReplay
import Theoretical.Machines.BitOracle.BitOracleFinite
import Theoretical.Machines.BitOracle.BitOracleObserve
import Theoretical.Hierarchy.Advice.AdaptiveBitClosure
import Theoretical.Hierarchy.Toda.TodaH1
import Theoretical.Hierarchy.Toda.TodaNPOracle
import Paper.Transcript
import Theoretical.Machines.Core.StackPhaseLink

/-! Complexity-class bridge lemmas used across E1–E7:
- `sigmaTwo_qbf`, `piTwo_qbf`: uniform `UnboundedFormula` QBF extraction from `InSigmaTwo` / `InPiTwo`.
- `sigmaThree_qbf`: uniform `UnboundedFormula` QBF extraction from `InSigmaThree`.
- `sigmaThree_of_tests`, `sigmaThree_padded`: `InSigmaThree` from 3-block `BitEmit.Tests`.
- `manyOne` closure for `InP`, `InNP`, `InSigmaTwo`, `InPiTwo`, `InSigmaThree`.
- `postCompose`, `oracleFold`, and finite-cutoff patching for `InP`, `InPNP`, `InBPP`, `InBPPNP`. -/

namespace NPOracle.SemanticGraph

open Turing StateTransition Polynomial
open ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate
open BitEmit BitOracleTime BitOracleReplay BitQuerySubstitution
open TodaExistential.Timed ParityBatchOneQuery AdaptiveSATBlocks BatchAdvice

private theorem encodeFormula_cast {a b : Nat} (h : a = b) (f : UnboundedFormula (Fin a)) :
    encodeFormula (f.renameInputs fun i => i.cast h) = encodeFormula f := by
  subst h
  induction f with
  | literal _ | input _ => rfl
  | neg _ ih => exact congrArg ([false, true, true] ++ ·) ih
  | @all k g ih =>
    simp only [UnboundedFormula.renameInputs, encodeFormula]
    congr 1; apply congrArg List.flatten; apply congrArg (List.map · _) (funext ih)
  | @any k g ih =>
    simp only [UnboundedFormula.renameInputs, encodeFormula]
    congr 1; apply congrArg List.flatten; apply congrArg (List.map · _) (funext ih)

private theorem append_val_lt {a b : Nat} (x : Transcript a) (y : Transcript b)
    (i : Fin (a + b)) (h : i.val < a) : Fin.append x y i = x ⟨i.val, h⟩ := by
  simp [Fin.append, Fin.addCases, h]; rfl

private theorem append_val_ge {a b : Nat} (x : Transcript a) (y : Transcript b)
    (i : Fin (a + b)) (h : ¬ i.val < a) : Fin.append x y i = y ⟨i.val - a, by omega⟩ := by
  simp [Fin.append, Fin.addCases, h]; rfl

/-! ### 1. Basic trace helper for `validTraceFormula` -/

theorem exists_trace_iff {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    (∃ t : Transcript C.gateCount, (validTraceFormula C).eval (Fin.append x t) = true) ↔
      C.eval x = true := by
  have h (t : Transcript C.gateCount) :
      (validTraceFormula C).eval (Fin.append x t) = true ↔
        Fin.append x t C.output = true ∧ C.Runs x (Fin.append x t) := by
    rw [trace_formula_correct]
    simp only [Fin.append_left]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hout, hv⟩ := (h t).mp ht
    rw [BooleanCircuit.eval, C.runs_unique x (C.values_run x) hv]
    exact hout
  · intro hx
    let v := C.values x C.gateCount le_rfl
    let t : Transcript C.gateCount := fun i => v (i.natAdd n)
    have hrun := C.values_run x
    have happ : Fin.append x t = v := by
      funext i
      by_cases hi : i.val < n
      · have : i = (⟨i.val, hi⟩ : Fin n).castAdd C.gateCount := Fin.ext rfl
        rw [this, Fin.append_left]
        exact (hrun.1 ⟨i.val, hi⟩).symm
      · have : i = (⟨i.val - n, by omega⟩ : Fin C.gateCount).natAdd n := Fin.ext (by simp; omega)
        rw [this, Fin.append_right]
    refine ⟨t, (h t).mpr ?_⟩
    rw [happ]
    exact ⟨hx, hrun⟩

/-- Turn a `BitEmit.Tests` predicate on `(w, x)` into a `WitnessProblem` agreeing pointwise. -/
theorem witnessProblem_of_tests' (p : Polynomial Nat)
    (test : (w : List Bool) → Transcript (p.eval w.length) → Bool)
    (ht : Tests (fun a : (Σ w : List Bool, Transcript (p.eval w.length)) => beforeInput a.1 a.2)
      (fun a => test a.1 a.2)) :
    ∃ (V : Verifier) (clock : Polynomial Nat),
      let P : WitnessProblem := ⟨V, clock, p⟩
      P.Total ∧ ∀ w (x : Transcript (p.eval w.length)), (P.predicate w).eval x = test w x := by
  obtain ⟨G, hG⟩ := ht
  let A := timedGenerator G
  let W := FiniteControl.restrict A.tm A.inputAlphabet A.outputAlphabet
  let clock := G.clock.comp (X + 1 + X + p)
  have hrun (w : List Bool) (x : Transcript (p.eval w.length)) :
      W.Runs (clock.eval w.length) (fixedInput w) x (test w x) := by
    let s := fixedInput w ++ List.ofFn x
    have val : G.generate s = [test w x] := hG ⟨w, x⟩
    have bound : clock.eval w.length = G.clock.eval s.length := by
      simp only [clock, eval_comp, eval_add, eval_X, eval_one, s, fixedInput,
        List.length_append, unary_length, List.length_ofFn]
    rw [bound]
    refine FiniteControl.simulate A.tm A.inputAlphabet A.outputAlphabet _ _ _
      (haltList A.tm ((G.generate s).map A.outputAlphabet.symm)) (A.outputsFun s) rfl ?_
    rw [BitMachineCompose.halt_at, val]; rfl
  exact ⟨W, clock, fun w x => ⟨test w x, hrun w x⟩,
    fun w x => W.circuit_eval (fixedInput w) x (clock.eval w.length) (test w x) (hrun w x)⟩

theorem rename_fin_append_cast {a b c : Nat} (h : a + b = c)
    (f : UnboundedFormula (Fin c)) (x : Transcript a) (y : Transcript b) :
    (f.renameInputs fun i => i.cast h.symm).eval (Fin.append x y) =
      f.eval fun i => Fin.append x y (i.cast h.symm) :=
  UnboundedFormula.rename_inputs_eval _ _ _

/-! ### 2. `InSigmaTwo` / `InPiTwo` uniform QBF extraction -/

theorem sigmaTwo_qbf {L : List Bool → Prop} (hL : InSigmaTwo L) :
    ∃ (px py : Polynomial Nat)
      (φ : ∀ w : List Bool, UnboundedFormula (Fin (px.eval w.length + py.eval w.length))),
      Computes (fun w => encodeFormula (φ w)) ∧
      ∀ w : List Bool, L w ↔
        ∃ x : Transcript (px.eval w.length), ∀ y : Transcript (py.eval w.length),
          (φ w).eval (Fin.append x y) = false := by
  obtain ⟨K, hK, p, hLK⟩ := hL
  obtain ⟨M, T, hM⟩ := pnp_sat hK
  let uLen : Polynomial Nat := X + 1 + X + p
  let steps : Polynomial Nat := T.comp uLen
  let QGen := BitOracleReplayTM.generator M false
  let RGen := BitOracleReplayTM.generator M true
  let S : Polynomial Nat := QGen.queryClock.comp ((uLen + 1 + uLen) + steps)
  let xPoly : Polynomial Nat := p + (steps + steps * S)
  let xSplit (w : List Bool) (x : Transcript (xPoly.eval w.length)) :
      Transcript (p.eval w.length) × Transcript (steps.eval w.length) ×
        Transcript (steps.eval w.length * S.eval w.length) :=
    let x' : Transcript (p.eval w.length + (steps.eval w.length + steps.eval w.length * S.eval w.length)) :=
      fun i => x (i.cast (by simp [xPoly]))
    let (t, rest) := readPair x'
    let (r, ws) := readPair rest
    (t, r, ws)
  let pred (w : List Bool) (x : Transcript (xPoly.eval w.length))
      (z : Transcript (S.eval w.length)) : Bool :=
    let (t, r, ws) := xSplit w x
    let u := frame w (List.ofFn t)
    let n := steps.eval w.length
    let sl := S.eval w.length
    let outBit := BitOracleReplay.report M (replay M u (List.ofFn r))
    let stepOk (i : Fin n) : Bool :=
      let qi := query M (replay M u (List.ofFn (NPOracle.history r i)))
      if r i then (paddedCircuit sl qi).eval (AdaptiveSATBlocks.readTable ws i)
      else !((paddedCircuit sl qi).eval z)
    outBit && decide (∀ i : Fin n, stepOk i = true)
  have hpred_iff : ∀ w, L w ↔ ∃ x : Transcript (xPoly.eval w.length),
      ∀ z : Transcript (S.eval w.length), pred w x z = true := by
    intro w
    rw [hLK w]
    have huLen (t : Transcript (p.eval w.length)) : (frame w (List.ofFn t)).length = uLen.eval w.length := by
      simp [frame, uLen, unary_length]; omega
    have hqBound (t : Transcript (p.eval w.length)) (r : Transcript (steps.eval w.length))
        (i : Fin (steps.eval w.length)) :
        (query M (replay M (frame w (List.ofFn t)) (List.ofFn (NPOracle.history r i)))).length ≤
          S.eval w.length := by
      let u := frame w (List.ofFn t)
      let past := List.ofFn (NPOracle.history r i)
      have hgen : QGen.generate (frame u past) = query M (replay M u past) :=
        BitOracleReplayTM.generate M false u past
      rw [← hgen]
      refine (IndexedGenerator.output_length QGen (frame u past)).trans ?_
      rw [show S.eval w.length = QGen.queryClock.eval ((uLen + 1 + uLen + steps).eval w.length) by
        simp [S]]
      apply nat_polynomial_eval_monotone QGen.queryClock
      simp only [frame, List.length_append, unary_length, past, List.length_ofFn,
        u, uLen, eval_add, eval_one, eval_X]
      have := i.isLt
      omega
    constructor
    · rintro ⟨t, hKu⟩
      let u := frame w (List.ofFn t)
      let n := steps.eval w.length
      let sl := S.eval w.length
      let Fsys := BitOracleReplay.system M CircuitSATGeneratorTM.SAT u n
      let r : Transcript n := run Fsys
      have hwsEx : ∀ i : Fin n, ∃ wi : Transcript sl,
          r i = true → (paddedCircuit sl (query M (replay M u (List.ofFn (NPOracle.history r i))))).eval wi = true := by
        intro i
        by_cases hri : r i = true
        · have hsat : CircuitSATGeneratorTM.SAT (query M (replay M u (List.ofFn (NPOracle.history r i)))) :=
            (run_spec Fsys i).mp hri
          have hbit := padded_circuit_sat_bit sl _ (hqBound t r i)
          have hans : answerBit (query M (replay M u (List.ofFn (NPOracle.history r i)))) = true :=
            by simpa [answerBit] using hsat
          rw [hans, circuit_sat_bit_true] at hbit
          obtain ⟨wi, hwi⟩ := hbit
          exact ⟨wi, fun _ => hwi⟩
        · exact ⟨fun _ => false, fun h => (hri h).elim⟩
      choose wf hwf using hwsEx
      let ws : Transcript (n * sl) := fun s => wf (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
      let x : Transcript (xPoly.eval w.length) :=
        fun i => Fin.append t (Fin.append r ws) (i.cast (by simp [xPoly, n, sl]))
      refine ⟨x, fun z => ?_⟩
      have hsp : xSplit w x = (t, r, ws) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i
        · dsimp [xSplit, readPair, x]
          rw [append_val_lt _ _ _ (by simp [i.isLt])]; rfl
        · dsimp [xSplit, readPair, x]
          rw [append_val_ge _ _ _ (by simp), append_val_lt _ _ _ (by simp; omega)]
          congr 1; ext; simp
        · dsimp [xSplit, readPair, x]
          rw [append_val_ge _ _ _ (by simp), append_val_ge _ _ _ (by simp; omega)]
          congr 1; ext; simp; omega
      obtain ⟨c, hrun, hhalt, hout⟩ := hM u
      have hrep : replay M u (List.ofFn r) = c := by
        have hteq : n = T.eval u.length := by simp [n, steps, u, huLen t]
        exact replay_run M CircuitSATGeneratorTM.SAT u n c (hteq ▸ hrun) hhalt
      have hchar : characteristic K u = true := by simpa [characteristic] using hKu
      simp only [pred, hsp, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · unfold BitOracleReplay.report; rw [hrep, hout, hchar]; rfl
      · intro i
        cases hri : r i with
        | true =>
          simp only [↓reduceIte]
          have hrt : AdaptiveSATBlocks.readTable ws i = wf i := by
            funext j; dsimp [AdaptiveSATBlocks.readTable, ws]; rw [Equiv.symm_apply_apply]
          rw [hrt]; exact hwf i hri
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
          have hunsat : ¬ CircuitSATGeneratorTM.SAT (query M (replay M u (List.ofFn (NPOracle.history r i)))) := by
            intro hs
            have : r i = true := (run_spec Fsys i).mpr hs
            exact Bool.noConfusion (hri.symm.trans this)
          have hbit := padded_circuit_sat_bit sl _ (hqBound t r i)
          have hans : answerBit (query M (replay M u (List.ofFn (NPOracle.history r i)))) = false := by
            simpa [answerBit] using hunsat
          rw [hans] at hbit
          cases hev : (paddedCircuit sl (query M (replay M u (List.ofFn (NPOracle.history r i))))).eval z with
          | false => rfl
          | true =>
            have hct : circuitSATBit (paddedCircuit sl (query M (replay M u (List.ofFn (NPOracle.history r i))))) = true := by
              rw [circuit_sat_bit_true]; exact ⟨z, hev⟩
            rw [hct] at hbit; cases hbit
    · rintro ⟨x, hx⟩
      generalize hsp : xSplit w x = x3
      obtain ⟨t, r, ws⟩ := x3
      let u := frame w (List.ofFn t)
      let n := steps.eval w.length
      let sl := S.eval w.length
      let Fsys := BitOracleReplay.system M CircuitSATGeneratorTM.SAT u n
      have hruns : Runs Fsys r := by
        intro i
        constructor
        · intro hri
          have h0 := (Bool.and_eq_true _ _).mp (hx (fun _ => false))
          have h0' : BitOracleReplay.report M (replay M u (List.ofFn r)) = true ∧
              ∀ i : Fin n, (if r i = true then
                (paddedCircuit sl (query M (replay M u (List.ofFn (NPOracle.history r i))))).eval (AdaptiveSATBlocks.readTable ws i)
              else !((paddedCircuit sl (query M (replay M u (List.ofFn (NPOracle.history r i))))).eval (fun _ => false))) = true := by
            have hx0 := hx (fun _ => false)
            dsimp only [pred] at hx0
            rw [hsp] at hx0
            simpa only [Bool.and_eq_true, decide_eq_true_eq] using hx0
          have hi := h0'.2 i
          rw [hri] at hi
          simp only [↓reduceIte] at hi
          have hbit := padded_circuit_sat_bit sl _ (hqBound t r i)
          have hct : circuitSATBit (paddedCircuit sl (query M (replay M u (List.ofFn (NPOracle.history r i))))) = true := by
            rw [circuit_sat_bit_true]; exact ⟨_, hi⟩
          rw [hct] at hbit
          simpa [answerBit, Fsys, BitOracleReplay.system] using hbit.symm
        · intro hsat
          dsimp only [Fsys, BitOracleReplay.system] at hsat
          by_contra hri
          have hrf : r i = false := Bool.eq_false_iff.mpr hri
          have hbit := padded_circuit_sat_bit sl _ (hqBound t r i)
          have hans : answerBit (query M (replay M u (List.ofFn (NPOracle.history r i)))) = true := by
            simpa [answerBit] using hsat
          rw [hans, circuit_sat_bit_true] at hbit
          obtain ⟨z, hz⟩ := hbit
          have hzx := hx z
          dsimp only [pred] at hzx
          rw [hsp] at hzx
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hzx
          have hi := hzx.2 i
          rw [hrf] at hi
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hi
          exact Bool.noConfusion (hz.symm.trans hi)
      have hreq : r = run Fsys := runs_unique hruns (run_spec Fsys)
      obtain ⟨c, hrun, hhalt, hout⟩ := hM u
      have hrep : replay M u (List.ofFn r) = c := by
        rw [hreq]
        have hteq : n = T.eval u.length := by simp [n, steps, u, huLen t]
        exact replay_run M CircuitSATGeneratorTM.SAT u n c (hteq ▸ hrun) hhalt
      have h0 := hx (fun _ => false)
      dsimp only [pred] at h0
      rw [hsp] at h0
      simp only [Bool.and_eq_true] at h0
      have hout' : BitOracleReplay.report M c = true := hrep ▸ h0.1
      unfold BitOracleReplay.report at hout'
      rw [hout] at hout'
      exact ⟨t, by simpa [characteristic, u] using hout'⟩
  -- Compile `!(pred w x z)` into a `BitEmit.Tests` predicate, then into a `WitnessProblem`.
  let combPoly := xPoly + S
  let negTest (w : List Bool) (xz : Transcript (combPoly.eval w.length)) : Bool :=
    let xz' : Transcript (xPoly.eval w.length + S.eval w.length) :=
      fun i => xz (i.cast (by simp [combPoly]))
    let (x, z) := readPair xz'
    !(pred w x z)
  have hnegTests : Tests (fun a : (Σ w : List Bool, Transcript (combPoly.eval w.length)) => beforeInput a.1 a.2)
      (fun a => negTest a.1 a.2) := by
    let A := Σ w : List Bool, Transcript (combPoly.eval w.length)
    let src := fun a : A => beforeInput a.1 a.2
    obtain ⟨hw, hxz⟩ := read_frame (s := src) (w := fun a => a.1) (r := fun a => List.ofFn a.2) (Writes.input src)
    let x' (a : A) : Transcript (xPoly.eval a.1.length) := fun i => a.2 (i.castLE (by simp [combPoly]))
    let z' (a : A) : Transcript (S.eval a.1.length) :=
      fun i => a.2 ⟨xPoly.eval a.1.length + i.val, by simp [combPoly]⟩
    let t' (a : A) : Transcript (p.eval a.1.length) := (xSplit a.1 (x' a)).1
    let r' (a : A) : Transcript (steps.eval a.1.length) := (xSplit a.1 (x' a)).2.1
    let ws' (a : A) : Transcript (steps.eval a.1.length * S.eval a.1.length) := (xSplit a.1 (x' a)).2.2
    have hp := hw.length.eval p
    have hn := hw.length.eval steps
    have hS := hw.length.eval S
    have hns := hn.mul hS
    have hxW : Writes src (fun a => List.ofFn (x' a)) :=
      (hxz.take (hw.length.eval xPoly)).eq fun a => by
        apply List.ext_getElem
        · simp [combPoly]
        · intro i _ _; simp [x']
    have hzW : Writes src (fun a => List.ofFn (z' a)) :=
      (hxz.drop (hw.length.eval xPoly)).eq fun a => by
        apply List.ext_getElem
        · simp [combPoly]
        · intro i _ _; simp [z']
    have htW : Writes src (fun a => List.ofFn (t' a)) :=
      (hxW.take hp).eq fun a => by
        apply List.ext_getElem
        · simp [xPoly]
        · intro i _ _; simp [t', xSplit, readPair]
    have hrW : Writes src (fun a => List.ofFn (r' a)) :=
      ((hxW.drop hp).take hn).eq fun a => by
        apply List.ext_getElem
        · simp [xPoly]
        · intro i _ _; simp [r', xSplit, readPair]
    have hwsW : Writes src (fun a => List.ofFn (ws' a)) :=
      (hxW.drop (hp.add hn)).eq fun a => by
        apply List.ext_getElem
        · simp [xPoly]; omega
        · intro i _ _; simp [ws', xSplit, readPair, Nat.add_assoc]
    have huW := mkFrame hw htW
    have houtT : Tests src (fun a => BitOracleReplay.report M (replay M (frame a.1 (List.ofFn (t' a))) (List.ofFn (r' a)))) :=
      (((mkFrame huW hrW).map ⟨RGen, rfl⟩).head).same fun a => by
        rw [BitOracleReplayTM.generate M true]; rfl
    let nf := fun a : A => steps.eval a.1.length
    have col := Counts.column src nf
    have histW := Writes.history (hrW.row nf) (fun v : Rows nf => v.2) col
    have qW := ((mkFrame (huW.row nf) histW).map ⟨QGen, rfl⟩).eq fun v =>
      BitOracleReplayTM.generate M false _ _
    have riT := Tests.digit (f := fun v : Rows nf => r' v.1) (hrW.row nf) (fun v => v.2) col
    have wiW := Writes.subrow (hS.row nf) (hwsW.row nf) (fun v : Rows nf => v.2) col
    have evY := evalSATWord_tests (hS.row nf) wiW qW
    have evN := evalSATWord_tests (hS.row nf) (hzW.row nf) qW
    have hstep := riT.cond evY evN.not
    have hall := Tests.every hn (fun a (i : Fin (nf a)) =>
      if r' a i then
        (paddedCircuit (S.eval a.1.length) (query M (replay M (frame a.1 (List.ofFn (t' a)))
          (List.ofFn (NPOracle.history (r' a) i))))).eval (AdaptiveSATBlocks.readTable (ws' a) i)
      else
        !((paddedCircuit (S.eval a.1.length) (query M (replay M (frame a.1 (List.ofFn (t' a)))
          (List.ofFn (NPOracle.history (r' a) i))))).eval (z' a))) hstep
    exact (houtT.and hall).not.same fun a => rfl
  obtain ⟨V, clock, htot, hev⟩ := witnessProblem_of_tests' combPoly negTest hnegTests
  let WP : WitnessProblem := ⟨V, clock, combPoly⟩
  let gPoly := WP.description.gates
  let py := S + gPoly
  have hArity (w : List Bool) :
      combPoly.eval w.length + (WP.predicate w).gateCount = xPoly.eval w.length + py.eval w.length := by
    have hg : (WP.predicate w).gateCount = gPoly.eval w.length := WP.description.gates_eval w
    simp [combPoly, py, hg, Nat.add_assoc]
  let φ (w : List Bool) : UnboundedFormula (Fin (xPoly.eval w.length + py.eval w.length)) :=
    (validTraceFormula (WP.predicate w)).renameInputs fun i => i.cast (hArity w)
  have hComp : Computes (fun w => encodeFormula (φ w)) := by
    have hsat : Computes WP.satWord := WP.generators.1
    have hcode : Writes (id : List Bool → List Bool) (fun w => encodeFormula (validTraceFormula (WP.predicate w))) :=
      (Writes.splitUnary (n := fun w => combPoly.eval w.length + (WP.predicate w).gateCount)
        (w := fun w => encodeFormula (validTraceFormula (WP.predicate w)))
        (Writes.from_function hsat id)).2
    exact (hcode.eq fun w => (encodeFormula_cast (hArity w) _).symm).computes
  refine ⟨xPoly, py, φ, hComp, fun w => ?_⟩
  rw [hpred_iff w]
  refine exists_congr fun x => ?_
  have hg : (WP.predicate w).gateCount = gPoly.eval w.length := WP.description.gates_eval w
  constructor
  · intro hx y
    let z : Transcript (S.eval w.length) := fun i => y (i.castLE (by simp [py]))
    let tr : Transcript (WP.predicate w).gateCount :=
      fun i => y ⟨S.eval w.length + i.val, by simp [py, ← hg]⟩
    let xz : Transcript (combPoly.eval w.length) :=
      fun i => Fin.append x z (i.cast (by simp [combPoly]))
    have hfv : (WP.predicate w).eval xz = false := by
      rw [hev w xz]; simp [negTest, hx z, readPair, xz, Fin.append, Fin.addCases]
    have hnot : ¬ (validTraceFormula (WP.predicate w)).eval (Fin.append xz tr) = true := by
      intro ht; exact Bool.noConfusion (((exists_trace_iff _ _).mp ⟨tr, ht⟩).symm.trans hfv)
    have hφeq : (φ w).eval (Fin.append x y) = (validTraceFormula (WP.predicate w)).eval (Fin.append xz tr) := by
      rw [UnboundedFormula.rename_inputs_eval]
      apply congrArg (validTraceFormula (WP.predicate w)).eval
      funext i
      have hcp : combPoly.eval w.length = xPoly.eval w.length + S.eval w.length := by simp [combPoly]
      by_cases h1 : i.val < xPoly.eval w.length
      · rw [append_val_lt x y _ (by simp [h1]), append_val_lt xz tr _ (by omega)]
        dsimp [xz]; rw [append_val_lt x z _ (by simp [h1])]
      · by_cases h2 : i.val < combPoly.eval w.length
        · rw [append_val_ge x y _ (by simp [h1]), append_val_lt xz tr _ h2]
          dsimp [xz]; rw [append_val_ge x z _ (by simp [h1])]; rfl
        · rw [append_val_ge x y _ (by simp [h1]), append_val_ge xz tr _ h2]
          dsimp [tr]; congr 1; ext; dsimp; omega
    rw [hφeq]; exact Bool.eq_false_iff.mpr hnot
  · intro hy z
    let xz : Transcript (combPoly.eval w.length) :=
      fun i => Fin.append x z (i.cast (by simp [combPoly]))
    by_contra hne
    have hpf : pred w x z = false := Bool.eq_false_iff.mpr hne
    have hnt : negTest w xz = true := by
      simp [negTest, hpf, readPair, xz, Fin.append, Fin.addCases]
    obtain ⟨tr, htr⟩ := (exists_trace_iff (WP.predicate w) xz).mpr (by rw [hev w xz]; exact hnt)
    let y : Transcript (py.eval w.length) :=
      fun i => Fin.append z tr (i.cast (by simp [py, hg]))
    have hφeq : (φ w).eval (Fin.append x y) = (validTraceFormula (WP.predicate w)).eval (Fin.append xz tr) := by
      rw [UnboundedFormula.rename_inputs_eval]
      apply congrArg (validTraceFormula (WP.predicate w)).eval
      funext i
      have hcp : combPoly.eval w.length = xPoly.eval w.length + S.eval w.length := by simp [combPoly]
      by_cases h1 : i.val < xPoly.eval w.length
      · rw [append_val_lt x y _ (by simp [h1]), append_val_lt xz tr _ (by omega)]
        dsimp [xz]; rw [append_val_lt x z _ (by simp [h1])]
      · by_cases h2 : i.val < combPoly.eval w.length
        · rw [append_val_ge x y _ (by simp [h1]), append_val_lt xz tr _ h2]
          dsimp [y, xz]
          rw [append_val_lt z tr _ (by simp; omega), append_val_ge x z _ (by simp [h1])]
        · rw [append_val_ge x y _ (by simp [h1]), append_val_ge xz tr _ h2]
          dsimp [y]; rw [append_val_ge z tr _ (by simp; omega)]
          congr 1; ext; dsimp; omega
    have := hy y
    rw [hφeq, htr] at this; cases this

theorem piTwo_qbf {L : List Bool → Prop} (hL : InPiTwo L) :
    ∃ (px py : Polynomial Nat)
      (φ : ∀ w : List Bool, UnboundedFormula (Fin (px.eval w.length + py.eval w.length))),
      Computes (fun w => encodeFormula (φ w)) ∧
      ∀ w : List Bool, L w ↔
        ∀ x : Transcript (px.eval w.length), ∃ y : Transcript (py.eval w.length),
          (φ w).eval (Fin.append x y) = true := by
  obtain ⟨px, py, φ, hC, hiff⟩ := sigmaTwo_qbf hL
  refine ⟨px, py, φ, hC, fun w => ?_⟩
  have h := not_congr (hiff w)
  simp only [not_not, not_exists, not_forall, Bool.not_eq_false] at h
  exact h

/-! ### 3. `InSigmaThree` uniform QBF extraction -/

theorem sigmaThree_qbf {L : List Bool → Prop} (hL : InSigmaThree L) :
    ∃ (px py pz : Polynomial Nat)
      (φ : ∀ w : List Bool, UnboundedFormula (Fin (px.eval w.length + (py.eval w.length + pz.eval w.length)))),
      Computes (fun w => encodeFormula (φ w)) ∧
      ∀ w : List Bool, L w ↔
        ∃ x : Transcript (px.eval w.length), ∀ y : Transcript (py.eval w.length),
          ∃ z : Transcript (pz.eval w.length),
            (φ w).eval (Fin.append x (Fin.append y z)) = true := by
  obtain ⟨V, clock, p, q, r, accept, hV⟩ := hL
  obtain ⟨W, time, hW⟩ := Ports.compile V accept p q r clock
  let D : Description := ⟨.existsBits p (.forallBits q (.existsBits r .done)), W, time⟩
  let gPoly := D.gates
  let pz := r + gPoly
  have hwidth (w : List Bool) : D.width w = p.eval w.length + (q.eval w.length + r.eval w.length) := by
    simp [Description.width, Description.prefixAt, D, Blocks.instantiate, TodaExistential.Word.order, TodaExistential.Numbering.join,
      TodaExistential.Numbering.empty, TodaExistential.Numbering.fin]
  have hArity (w : List Bool) :
      D.width w + (D.matrixAt w).gateCount = p.eval w.length + (q.eval w.length + pz.eval w.length) := by
    rw [D.gates_eval w, hwidth w]
    simp [pz, gPoly, Nat.add_assoc]
  let φ (w : List Bool) : UnboundedFormula (Fin (p.eval w.length + (q.eval w.length + pz.eval w.length))) :=
    (validTraceFormula (D.matrixAt w)).renameInputs fun i => i.cast (hArity w)
  have hComp : Computes (fun w => encodeFormula (φ w)) := by
    have hsat := (D.trace_generators D.gate_writer).1
    have hcode : Writes (id : List Bool → List Bool)
        (fun w => encodeFormula (validTraceFormula (D.matrixAt w))) :=
      (Writes.splitUnary (n := fun w => D.width w + (D.matrixAt w).gateCount)
        (w := fun w => encodeFormula (validTraceFormula (D.matrixAt w)))
        (Writes.from_function hsat id)).2
    exact (hcode.eq fun w => (encodeFormula_cast (hArity w) _).symm).computes
  refine ⟨p, q, pz, φ, hComp, fun w => ?_⟩
  have hLw : L w ↔ ThreeBlockTime.Prefix true (p.eval w.length) (q.eval w.length) (r.eval w.length)
      (fun a b c => V.runs clock w a b c accept) := by
    have hc : characteristic L w = true ↔ L w := by simp [characteristic]
    exact hc.symm.trans (hV w).2
  rw [hLw]
  simp only [ThreeBlockTime.Prefix, ↓reduceIte]
  refine exists_congr fun x => forall_congr' fun y => ?_
  have hg : (D.matrixAt w).gateCount = gPoly.eval w.length := D.gates_eval w
  constructor
  · rintro ⟨c, hc⟩
    let inp : Transcript (D.width w) :=
      fun i => Fin.append x (Fin.append y c) (i.cast (hwidth w))
    have hinp : List.ofFn inp = List.ofFn x ++ (List.ofFn y ++ List.ofFn c) := by
      rw [← list_ofFn_finAppend, ← list_ofFn_finAppend]
      apply List.ext_getElem
      · simp only [List.length_ofFn, hwidth w]
      · intro i _ _; simp only [List.getElem_ofFn, inp]; rfl
    have hr := hW w _ _ _ accept inp List.length_ofFn List.length_ofFn List.length_ofFn hinp hc
    simp only [BEq.rfl] at hr
    have hev := W.circuit_eval (fixedInput w) inp (time.eval w.length) true hr
    obtain ⟨tr, htr⟩ := (exists_trace_iff (D.matrixAt w) inp).mpr hev
    let z : Transcript (pz.eval w.length) := fun i => Fin.append c tr (i.cast (by simp [pz, hg]))
    refine ⟨z, ?_⟩
    rw [UnboundedFormula.rename_inputs_eval]
    have hEq : (fun i : Fin (D.width w + (D.matrixAt w).gateCount) =>
        Fin.append x (Fin.append y z) (i.cast (hArity w))) = Fin.append inp tr := by
      funext i
      have hww := hwidth w
      by_cases h1 : i.val < p.eval w.length
      · rw [append_val_lt x _ _ (by simp [h1]), append_val_lt inp tr _ (by omega)]
        dsimp [inp]; rw [append_val_lt x _ _ (by simp [h1])]
      · by_cases h2 : i.val < p.eval w.length + q.eval w.length
        · rw [append_val_ge x _ _ (by simp [h1]), append_val_lt y z _ (by simp; omega),
            append_val_lt inp tr _ (by omega)]
          dsimp [inp]; rw [append_val_ge x _ _ (by simp [h1]), append_val_lt y c _ (by simp; omega)]
        · by_cases h3 : i.val < D.width w
          · rw [append_val_ge x _ _ (by simp [h1]), append_val_ge y z _ (by simp; omega),
              append_val_lt inp tr _ h3]
            dsimp [inp, z]
            rw [append_val_ge x _ _ (by simp [h1]), append_val_ge y c _ (by simp; omega),
              append_val_lt c tr _ (by simp; omega)]
          · rw [append_val_ge x _ _ (by simp [h1]), append_val_ge y z _ (by simp; omega),
              append_val_ge inp tr _ h3]
            dsimp [z]; rw [append_val_ge c tr _ (by simp; omega)]
            congr 1; ext; dsimp; omega
    rwa [hEq]
  · rintro ⟨z, hz⟩
    let c : Transcript (r.eval w.length) := fun i => z (i.castLE (by simp [pz]))
    let tr : Transcript (D.matrixAt w).gateCount :=
      fun i => z ⟨r.eval w.length + i.val, by simp [pz, ← hg]⟩
    let inp : Transcript (D.width w) :=
      fun i => Fin.append x (Fin.append y c) (i.cast (hwidth w))
    rw [UnboundedFormula.rename_inputs_eval] at hz
    have hEq : (fun i : Fin (D.width w + (D.matrixAt w).gateCount) =>
        Fin.append x (Fin.append y z) (i.cast (hArity w))) = Fin.append inp tr := by
      funext i
      have hww := hwidth w
      by_cases h1 : i.val < p.eval w.length
      · rw [append_val_lt x _ _ (by simp [h1]), append_val_lt inp tr _ (by omega)]
        dsimp [inp]; rw [append_val_lt x _ _ (by simp [h1])]
      · by_cases h2 : i.val < p.eval w.length + q.eval w.length
        · rw [append_val_ge x _ _ (by simp [h1]), append_val_lt y z _ (by simp; omega),
            append_val_lt inp tr _ (by omega)]
          dsimp [inp]; rw [append_val_ge x _ _ (by simp [h1]), append_val_lt y c _ (by simp; omega)]
        · by_cases h3 : i.val < D.width w
          · rw [append_val_ge x _ _ (by simp [h1]), append_val_ge y z _ (by simp; omega),
              append_val_lt inp tr _ h3]
            dsimp [inp, c]
            rw [append_val_ge x _ _ (by simp [h1]), append_val_ge y c _ (by simp; omega)]; rfl
          · rw [append_val_ge x _ _ (by simp [h1]), append_val_ge y z _ (by simp; omega),
              append_val_ge inp tr _ h3]
            dsimp [tr]; congr 1; ext; dsimp; omega
    rw [hEq] at hz
    have hev : (D.matrixAt w).eval inp = true := (exists_trace_iff _ _).mp ⟨tr, hz⟩
    have hinp : List.ofFn inp = List.ofFn x ++ (List.ofFn y ++ List.ofFn c) := by
      rw [← list_ofFn_finAppend, ← list_ofFn_finAppend]
      apply List.ext_getElem
      · simp only [List.length_ofFn, hwidth w]
      · intro i _ _; simp only [List.getElem_ofFn, inp]; rfl
    obtain ⟨bit, hbit⟩ := (hV w).1 x y c
    have hr := hW w _ _ _ bit inp List.length_ofFn List.length_ofFn List.length_ofFn hinp hbit
    have hev' := W.circuit_eval (fixedInput w) inp (time.eval w.length) (bit == accept) hr
    have hba : (bit == accept) = true := hev'.symm.trans hev
    exact ⟨c, beq_iff_eq.mp hba ▸ hbit⟩

/-! ### 4. `InSigmaThree` from 3-block `BitEmit.Tests` via a 4-port packer TM2 -/

namespace PackFourTM

inductive Stack where
  | port (i : Fin 4)
  | rev | len | out
  deriving DecidableEq, Fintype

inductive Label where
  | copy (i : Fin 4) (framed : Bool)
  | emit (i : Fin 4) (framed : Bool)
  | pad (i : Fin 4)
  | next (i : Fin 4)
  | done
  deriving DecidableEq, Fintype

abbrev Reg := Option Bool
abbrev Code := TM2.Stmt (fun _ : Stack => Bool) Label Reg

def instructions : Label → Code
  | .copy i fr =>
    .pop (.port i) (fun _ b => b)
      (.branch (fun r => r.isSome)
        (.push .rev (fun r => r.getD false) (.load (fun _ => none) (.goto fun _ => .copy i fr)))
        (.load (fun _ => none) (.goto fun _ => .emit i fr)))
  | .emit i fr =>
    .pop .rev (fun _ b => b)
      (.branch (fun r => r.isSome)
        (.push .out (fun r => r.getD false)
          (.branch (fun _ => fr)
            (.push .len (fun _ => true) (.load (fun _ => none) (.goto fun _ => .emit i fr)))
            (.load (fun _ => none) (.goto fun _ => .emit i fr))))
        (.load (fun _ => none)
          (.branch (fun _ => fr)
            (.push .out (fun _ => false) (.goto fun _ => .pad i))
            (.goto fun _ => .next i))))
  | .pad i =>
    .pop .len (fun _ b => b)
      (.branch (fun r => r.isSome)
        (.push .out (fun _ => true) (.load (fun _ => none) (.goto fun _ => .pad i)))
        (.load (fun _ => none) (.goto fun _ => .next i)))
  | .next i =>
    match i with
    | ⟨3, _⟩ => .goto fun _ => .copy 2 true
    | ⟨2, _⟩ => .goto fun _ => .copy 1 true
    | ⟨1, _⟩ => .goto fun _ => .copy 0 true
    | _ => .goto fun _ => .done
  | .done => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .port 0
  k₁ := .out
  Γ := fun _ => Bool
  Λ := Label
  main := .copy 3 false
  σ := Reg
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def packed (w a b c : List Bool) : List Bool :=
  unary w.length ++ w ++ unary a.length ++ a ++ unary b.length ++ b ++ c

private abbrev Runs (x y : machine.Cfg) (t : Nat) :=
  Nonempty (EvalsToInTime machine.step x (some y) t)

private theorem trans {x y z : machine.Cfg} {p q : Nat} (h1 : Runs x y p) (h2 : Runs y z q) :
    Runs x z (p + q) := by
  obtain ⟨h1⟩ := h1; obtain ⟨h2⟩ := h2
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step p q x y (some z) h1 h2⟩

private theorem one {x y : machine.Cfg} (h : machine.step x = some y) : Runs x y 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem runs_rw {l1 l2 : Option Label} {r1 r2 : Reg} {s1 s1' s2 s2' : Stack → List Bool} {t : Nat}
    (h : Runs ⟨l1, r1, s1⟩ ⟨l2, r2, s2⟩ t) (h1 : s1' = s1) (h2 : s2' = s2) :
    Runs ⟨l1, r1, s1'⟩ ⟨l2, r2, s2'⟩ t := by
  subst h1; subst h2; exact h

private theorem copy_run (i : Fin 4) (fr : Bool) (stk : Stack → List Bool) (xs rv : List Bool) :
    Runs ⟨some (.copy i fr), none, Function.update (Function.update stk (.port i) xs) .rev rv⟩
      ⟨some (.emit i fr), none, Function.update (Function.update stk (.port i) []) .rev (xs.reverse ++ rv)⟩
      (xs.length + 1) := by
  induction xs generalizing rv with
  | nil =>
    refine one ?_
    simp [machine, instructions, FinTM2.step, TM2.step, TM2.stepAux, Function.update]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext k; cases k with
    | port j => fin_cases i <;> fin_cases j <;> rfl
    | _ => rfl
  | cons x xs ih =>
    have hstep : machine.step
        ⟨some (.copy i fr), none, Function.update (Function.update stk (.port i) (x :: xs)) .rev rv⟩ =
        some ⟨some (.copy i fr), none, Function.update (Function.update stk (.port i) xs) .rev (x :: rv)⟩ := by
      simp [machine, instructions, FinTM2.step, TM2.step, TM2.stepAux, Function.update]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext k
      cases k with
      | rev => rfl
      | port j => fin_cases i <;> fin_cases j <;> rfl
      | len | out => rfl
    obtain ⟨h⟩ := trans (one hstep) (ih (x :: rv))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans (by simp; omega)⟩⟩

private theorem emit_run (i : Fin 4) (fr : Bool) (stk : Stack → List Bool) (rv ln ou : List Bool) :
    Runs ⟨some (.emit i fr), none,
        Function.update (Function.update (Function.update stk .rev rv) .len ln) .out ou⟩
      ⟨some (if fr then .pad i else .next i), none,
        Function.update (Function.update (Function.update stk .rev []) .len
          (if fr then List.replicate rv.length true ++ ln else ln)) .out
          (if fr then false :: (rv.reverse ++ ou) else rv.reverse ++ ou)⟩
      (rv.length + 1) := by
  induction rv generalizing ln ou with
  | nil =>
    refine one ?_
    cases fr <;> (
      simp [machine, instructions, FinTM2.step, TM2.step, TM2.stepAux, Function.update];
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext k; cases k <;> rfl)
  | cons x rv ih =>
    have hstep : machine.step ⟨some (.emit i fr), none,
        Function.update (Function.update (Function.update stk .rev (x :: rv)) .len ln) .out ou⟩ =
        some ⟨some (.emit i fr), none,
        Function.update (Function.update (Function.update stk .rev rv) .len
          (if fr then true :: ln else ln)) .out (x :: ou)⟩ := by
      cases fr <;> (
        simp [machine, instructions, FinTM2.step, TM2.step, TM2.stepAux, Function.update];
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext k; cases k <;> rfl)
    obtain ⟨h⟩ := trans (one hstep) (ih (if fr then true :: ln else ln) (x :: ou))
    have hrep : List.replicate rv.length true ++ true :: ln = List.replicate (rv.length + 1) true ++ ln := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    cases fr <;> simp only [↓reduceIte, Bool.false_eq_true, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.length_cons, hrep] at h ⊢ <;>
      exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩⟩

private theorem pad_run (i : Fin 4) (stk : Stack → List Bool) (k : Nat) (ou : List Bool) :
    Runs ⟨some (.pad i), none, Function.update (Function.update stk .len (List.replicate k true)) .out ou⟩
      ⟨some (.next i), none, Function.update (Function.update stk .len []) .out (List.replicate k true ++ ou)⟩
      (k + 1) := by
  induction k generalizing ou with
  | zero =>
    refine one ?_
    simp [machine, instructions, FinTM2.step, TM2.step, TM2.stepAux, Function.update]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s; cases s <;> rfl
  | succ k ih =>
    have hstep : machine.step
        ⟨some (.pad i), none, Function.update (Function.update stk .len (true :: List.replicate k true)) .out ou⟩ =
        some ⟨some (.pad i), none, Function.update (Function.update stk .len (List.replicate k true)) .out (true :: ou)⟩ := by
      simp [machine, instructions, FinTM2.step, TM2.step, TM2.stepAux, Function.update]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s; cases s <;> rfl
    obtain ⟨h⟩ := trans (one hstep) (ih (true :: ou))
    have hrep : List.replicate k true ++ true :: ou = List.replicate (k + 1) true ++ ou := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep] at h
    exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩⟩

def bank (w a b c ou : List Bool) : Stack → List Bool
  | .port 0 => w
  | .port 1 => a
  | .port 2 => b
  | .port 3 => c
  | .rev | .len => []
  | .out => ou

private theorem pack_one (i : Fin 4) (fr : Bool) (xs ou : List Bool) (stk : Stack → List Bool)
    (hrev : stk .rev = []) (hlen : stk .len = []) (hout : stk .out = ou) :
    Runs ⟨some (.copy i fr), none, Function.update stk (.port i) xs⟩
      ⟨some (.next i), none,
        Function.update (Function.update stk (.port i) []) .out
          (if fr then unary xs.length ++ xs ++ ou else xs ++ ou)⟩
      (3 * xs.length + 3) := by
  have h1 := runs_rw (copy_run i fr stk xs [])
    (s1' := Function.update stk (.port i) xs)
    (s2' := Function.update (Function.update stk (.port i) []) .rev xs.reverse)
    (by funext k; cases k with | port j => fin_cases i <;> fin_cases j <;> rfl | rev => simp [Function.update, hrev]; rfl | len | out => rfl)
    (by simp; rfl)
  have h2 := runs_rw (emit_run i fr (Function.update stk (.port i) []) xs.reverse [] ou)
    (s1' := Function.update (Function.update stk (.port i) []) .rev xs.reverse)
    (by funext k; cases k with | port j => fin_cases i <;> fin_cases j <;> rfl | rev => simp [Function.update]; rfl | len => simp [Function.update, hlen]; rfl | out => simp [Function.update, hout]; rfl)
    rfl
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h2
  cases fr with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    have h2' := runs_rw h2 rfl
      (s2' := Function.update (Function.update stk (.port i) []) .out (xs ++ ou))
      (by funext k; cases k with | port j => fin_cases i <;> fin_cases j <;> rfl | rev => simp [Function.update, hrev]; rfl | len => simp [Function.update, hlen]; rfl | out => rfl)
    obtain ⟨h⟩ := trans h1 h2'
    exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩⟩
  | true =>
    simp only [↓reduceIte] at h2 ⊢
    have h2' := runs_rw h2 rfl
      (s2' := Function.update (Function.update (Function.update stk (.port i) []) .len (List.replicate xs.length true)) .out (false :: (xs ++ ou)))
      (by funext k; cases k with | port j => fin_cases i <;> fin_cases j <;> rfl | rev => simp [Function.update, hrev]; rfl | len => rfl | out => rfl)
    have h3' := runs_rw (pad_run i (Function.update stk (.port i) []) xs.length (false :: (xs ++ ou))) rfl
      (s2' := Function.update (Function.update stk (.port i) []) .out (unary xs.length ++ xs ++ ou))
      (by funext k; cases k with | port j => fin_cases i <;> fin_cases j <;> rfl | rev => rfl | len => simp [Function.update, hlen]; rfl | out => simp [Function.update, unary, List.append_assoc]; rfl)
    obtain ⟨h⟩ := trans (trans h1 h2') h3'
    exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩⟩

theorem run_all (w a b c : List Bool) :
    Runs ⟨some machine.main, machine.initialState, bank w a b c []⟩
      (haltList machine (packed w a b c))
      (3 * (w.length + a.length + b.length + c.length) + 17) := by
  have p3 := pack_one 3 false c [] (bank w a b [] []) rfl rfl rfl
  have s3 : machine.step ⟨some (.next 3), none, bank w a b [] c⟩ = some ⟨some (.copy 2 true), none, bank w a b [] c⟩ := rfl
  have p2 := pack_one 2 true b c (bank w a [] [] c) rfl rfl rfl
  have s2 : machine.step ⟨some (.next 2), none, bank w a [] [] (unary b.length ++ b ++ c)⟩ =
      some ⟨some (.copy 1 true), none, bank w a [] [] (unary b.length ++ b ++ c)⟩ := rfl
  have p1 := pack_one 1 true a (unary b.length ++ b ++ c) (bank w [] [] [] (unary b.length ++ b ++ c)) rfl rfl rfl
  have s1 : machine.step ⟨some (.next 1), none, bank w [] [] [] (unary a.length ++ a ++ (unary b.length ++ b ++ c))⟩ =
      some ⟨some (.copy 0 true), none, bank w [] [] [] (unary a.length ++ a ++ (unary b.length ++ b ++ c))⟩ := rfl
  have p0 := pack_one 0 true w (unary a.length ++ a ++ (unary b.length ++ b ++ c))
    (bank [] [] [] [] (unary a.length ++ a ++ (unary b.length ++ b ++ c))) rfl rfl rfl
  have s0 : machine.step ⟨some (.next 0), none, bank [] [] [] [] (packed w a b c)⟩ =
      some ⟨some .done, none, bank [] [] [] [] (packed w a b c)⟩ := rfl
  have sd : machine.step ⟨some .done, none, bank [] [] [] [] (packed w a b c)⟩ =
      some (haltList machine (packed w a b c)) := by
    simp [machine, instructions, haltList, FinTM2.step, TM2.step, TM2.stepAux]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext k; cases k with | port i => fin_cases i <;> rfl | _ => rfl
  have e3 : Function.update (bank w a b [] []) (.port 3) c = bank w a b c [] := by
    funext k; cases k with | port i => fin_cases i <;> rfl | _ => rfl
  have e3' : Function.update (Function.update (bank w a b [] []) (.port 3) []) .out c = bank w a b [] c := by
    funext k; cases k with | port i => fin_cases i <;> simp [bank] | _ => simp [bank]
  have e2 : Function.update (bank w a [] [] c) (.port 2) b = bank w a b [] c := by
    funext k; cases k with | port i => fin_cases i <;> rfl | _ => rfl
  have e2' : Function.update (Function.update (bank w a [] [] c) (.port 2) []) .out (unary b.length ++ b ++ c) =
      bank w a [] [] (unary b.length ++ b ++ c) := by
    funext k; cases k with | port i => fin_cases i <;> simp [bank] | _ => simp [bank]
  have e1 : Function.update (bank w [] [] [] (unary b.length ++ b ++ c)) (.port 1) a =
      bank w a [] [] (unary b.length ++ b ++ c) := by
    funext k; cases k with | port i => fin_cases i <;> rfl | _ => rfl
  have e1' : Function.update (Function.update (bank w [] [] [] (unary b.length ++ b ++ c)) (.port 1) []) .out
      (unary a.length ++ a ++ (unary b.length ++ b ++ c)) =
      bank w [] [] [] (unary a.length ++ a ++ (unary b.length ++ b ++ c)) := by
    funext k; cases k with | port i => fin_cases i <;> simp [bank] | _ => simp [bank]
  have e0 : Function.update (bank [] [] [] [] (unary a.length ++ a ++ (unary b.length ++ b ++ c))) (.port 0) w =
      bank w [] [] [] (unary a.length ++ a ++ (unary b.length ++ b ++ c)) := by
    funext k; cases k with | port i => fin_cases i <;> rfl | _ => rfl
  have e0' : Function.update (Function.update (bank [] [] [] [] (unary a.length ++ a ++ (unary b.length ++ b ++ c))) (.port 0) []) .out
      (unary w.length ++ w ++ (unary a.length ++ a ++ (unary b.length ++ b ++ c))) =
      bank [] [] [] [] (packed w a b c) := by
    funext k; cases k with
    | port i => fin_cases i <;> simp [bank]
    | rev | len => simp [bank]
    | out => simp [bank, packed, List.append_assoc]
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at p3 p2 p1 p0
  have p3 := runs_rw p3 e3.symm e3'.symm
  have p2 := runs_rw p2 e2.symm e2'.symm
  have p1 := runs_rw p1 e1.symm e1'.symm
  have p0 := runs_rw p0 e0.symm e0'.symm
  obtain ⟨h⟩ := trans (trans (trans (trans (trans (trans (trans (trans p3 (one s3)) p2) (one s2)) p1) (one s1)) p0) (one s0)) (one sd)
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans (by omega)⟩⟩

end PackFourTM

/-- `InSigmaThree` from a `BitEmit.Tests` predicate on `frame (frame (frame w a) b) c`. -/
theorem sigmaThree_of_tests {L : List Bool → Prop} (p q r : Polynomial Nat)
    (test : (w : List Bool) → Transcript (p.eval w.length) →
      Transcript (q.eval w.length) → Transcript (r.eval w.length) → Bool)
    (ht : Tests (fun z : (Σ w : List Bool, Transcript (p.eval w.length) ×
        Transcript (q.eval w.length) × Transcript (r.eval w.length)) =>
        PackFourTM.packed z.1 (List.ofFn z.2.1) (List.ofFn z.2.2.1) (List.ofFn z.2.2.2))
      (fun z => test z.1 z.2.1 z.2.2.1 z.2.2.2))
    (h : ∀ w, L w ↔ ∃ a, ∀ b, ∃ c, test w a b c = true) :
    InSigmaThree L := by
  obtain ⟨G, hG⟩ := ht
  let out : PackFourTM.machine.Γ PackFourTM.machine.k₁ ≃ Bool := Equiv.refl Bool
  let inp : G.machine.Γ G.machine.k₀ ≃ Bool := Equiv.cast G.inputBool
  let M := BitMachineCompose.machine PackFourTM.machine G.machine out inp
  let load (w a b c : List Bool) : (k : M.K) → List (M.Γ k) :=
    StackPhaseLink.place (BitMachineCompose.firstPhase PackFourTM.machine G.machine)
      (fun _ => []) (PackFourTM.bank w a b c [])
  let V : ThreeBlockTime.Verifier := {
    tm := M
    port := fun i => .inl (.port i)
    distinct := fun i j hij => by cases hij; rfl
    binary := fun _ => rfl
    output := G.outputBool
    load := load
    reads := fun w a b c i => by
      have h := StackPhaseLink.place_here (BitMachineCompose.firstPhase PackFourTM.machine G.machine)
        (fun _ _ h => Sum.inl.inj h) (fun _ => []) (PackFourTM.bank w a b c []) (.port i)
      refine h.trans ?_
      fin_cases i <;> rfl
    blank := fun w a b c k hk => by
      cases k with
      | inl s =>
        have h := StackPhaseLink.place_here (BitMachineCompose.firstPhase PackFourTM.machine G.machine)
          (fun _ _ h => Sum.inl.inj h) (fun _ => []) (PackFourTM.bank w a b c []) s
        refine h.trans ?_
        cases s with
        | port i => exact (hk ⟨i, rfl⟩).elim
        | rev | len | out => rfl
      | inr _ =>
        exact StackPhaseLink.place_other _ (fun _ => []) _ _ (by rintro ⟨_, e⟩; cases e) }
  let tot := X + p + q + r
  let pkLen := C 2 * (X + p + q) + r + C 3
  let clock : Polynomial Nat :=
    (C 3 * tot + C 17) + G.clock.comp pkLen + C 2 * pkLen + C 4
  refine ⟨V, clock, p, q, r, true, fun w => ?_⟩
  have hrun (a : Transcript (p.eval w.length)) (b : Transcript (q.eval w.length))
      (c : Transcript (r.eval w.length)) :
      V.runs clock w (List.ofFn a) (List.ofFn b) (List.ofFn c) (test w a b c) := by
    let pk := PackFourTM.packed w (List.ofFn a) (List.ofFn b) (List.ofFn c)
    have hpkLen : pk.length = pkLen.eval w.length := by
      simp only [pk, PackFourTM.packed, pkLen, List.length_append, List.length_ofFn,
        unary_length, eval_add, eval_mul, eval_C, eval_X]
      omega
    have p1 := StackPhaseLink.embed_run (BitMachineCompose.firstPhase PackFourTM.machine G.machine)
      (fun _ _ h => Sum.inl.inj h) (fun _ => rfl) (fun _ => [])
      PackFourTM.machine.m (BitMachineCompose.instructions PackFourTM.machine G.machine out inp)
      (fun _ => rfl) (PackFourTM.run_all w (List.ofFn a) (List.ofFn b) (List.ofFn c))
    obtain ⟨gRun⟩ := G.runs pk
    have hGeq : G.generate pk = [test w a b c] := hG ⟨w, a, b, c⟩
    rw [hGeq] at gRun
    have p2 := StackPhaseLink.embed_run (BitMachineCompose.secondPhase PackFourTM.machine G.machine)
      (fun _ _ h => Option.some.inj (Sum.inr.inj h)) (fun _ => rfl) (fun _ => [])
      G.machine.m (BitMachineCompose.instructions PackFourTM.machine G.machine out inp)
      (fun _ => rfl) ⟨gRun⟩
    have hbr' := BitMachineCompose.run_bridge (out := out) (inp := inp) pk
    have hbr := (show pk.map out.symm = pk from List.map_id pk) ▸ hbr'
    have hbs := BitMachineCompose.bridge_start (out := out) (inp := inp) pk
    have hbf : M.step (StackPhaseLink.image (BitMachineCompose.secondPhase PackFourTM.machine G.machine)
        (fun _ => []) (haltList G.machine (cast (congrArg List G.outputBool.symm) [test w a b c]))) =
        some (haltList M (cast (congrArg List G.outputBool.symm) [test w a b c])) := by
      refine congrArg (fun t => some (TM2.Cfg.mk (none : Option _)
        (Sum.inl PackFourTM.machine.initialState : BitMachineCompose.Register PackFourTM.machine G.machine) t)) ?_
      apply StackPhaseLink.place_agrees _ (fun _ _ h => Option.some.inj (Sum.inr.inj h))
      · intro k
        by_cases h : k = G.machine.k₁
        · subst k
          exact (BitMachineCompose.halt_at M _).trans (BitMachineCompose.halt_at G.machine _).symm
        · exact (BitMachineCompose.halt_else M _ (fun e => h (Option.some.inj (Sum.inr.inj e)))).trans
            (BitMachineCompose.halt_else G.machine _ h).symm
      · intro k h
        rcases k with (x | (_ | y))
        · exact BitMachineCompose.halt_else M (cast (congrArg List G.outputBool.symm) [test w a b c]) Sum.inl_ne_inr
        · exact BitMachineCompose.halt_else M (cast (congrArg List G.outputBool.symm) [test w a b c]) (fun e => Option.some_ne_none _ (Sum.inr.inj e).symm)
        · exact (h ⟨y, rfl⟩).elim
    have hmap : pk.map inp.symm = cast (congrArg List G.inputBool.symm) pk :=
      BitOracleAppendInput.map_asTape G.inputBool pk
    have p2' : BitMachineCompose.RunsIn out inp
        (StackPhaseLink.image (BitMachineCompose.secondPhase PackFourTM.machine G.machine) (fun _ => [])
          (initList G.machine (pk.map inp.symm)))
        (StackPhaseLink.image (BitMachineCompose.secondPhase PackFourTM.machine G.machine) (fun _ => [])
          (haltList G.machine (cast (congrArg List G.outputBool.symm) [test w a b c])))
        (G.clock.eval pk.length) := by rw [hmap]; exact p2
    obtain ⟨⟨ev, hle⟩⟩ := BitMachineCompose.follow (BitMachineCompose.follow (BitMachineCompose.follow
      (BitMachineCompose.follow p1 (BitMachineCompose.one hbs)) hbr) p2') (BitMachineCompose.one hbf)
    refine ⟨haltList M (cast (congrArg List G.outputBool.symm) [test w a b c]),
      ⟨⟨ev, hle.trans ?_⟩⟩, rfl, ?_⟩
    · simp only [clock, tot, pkLen, hpkLen, eval_add, eval_mul, eval_C, eval_X, eval_comp,
        List.length_ofFn]; omega
    · exact BitMachineCompose.halt_at M (cast (congrArg List G.outputBool.symm) [test w a b c])
  constructor
  · intro a b c; exact ⟨test w a b c, hrun a b c⟩
  · have hc : characteristic L w = true ↔ L w := by simp [characteristic]
    rw [hc, h w]
    simp only [ThreeBlockTime.Prefix, ↓reduceIte]
    refine exists_congr fun a => forall_congr' fun b => exists_congr fun c => ?_
    constructor
    · intro ht; exact ht ▸ hrun a b c
    · intro hr
      obtain ⟨d1, ⟨e1, _⟩, hl1, ho1⟩ := hr
      obtain ⟨d2, ⟨e2, _⟩, hl2, ho2⟩ := hrun a b c
      have hterm : ∀ d : V.tm.Cfg, d.l = none → V.tm.step d = none := by
        rintro ⟨l, _, _⟩ hl; cases hl; rfl
      have hdeq : d1 = d2 := Part.mem_unique
        (mem_eval.mpr ⟨reaches_of_evalsTo _ e1, hterm d1 hl1⟩)
        (mem_eval.mpr ⟨reaches_of_evalsTo _ e2, hterm d2 hl2⟩)
      subst hdeq
      have heq := ho1.symm.trans ho2
      have hcastEq : ∀ {α β : Type} (e : α = β) {x y : α}, cast e x = cast e y → x = y := by
        rintro _ _ rfl _ _ h; exact h
      have := (List.cons.inj (hcastEq _ heq)).1
      exact this.symm

/-- Read the 4 components `(w, a, b, c)` from `PackFourTM.packed w a b c` in `BitEmit`. -/
theorem read_packed {A : Type} {s w a b c : A → List Bool}
    (h : Writes s (fun z => PackFourTM.packed (w z) (a z) (b z) (c z))) :
    Writes s w ∧ Writes s a ∧ Writes s b ∧ Writes s c := by
  have h1 : Writes s (fun z => frame (w z) (frame (a z) (frame (b z) (c z)))) :=
    h.eq fun z => by simp [PackFourTM.packed, frame, List.append_assoc]
  obtain ⟨hw, r1⟩ := read_frame h1
  obtain ⟨ha, r2⟩ := read_frame r1
  obtain ⟨hb, hc⟩ := read_frame r2
  exact ⟨hw, ha, hb, hc⟩

/-! ### 5. Closure under `ManyOneReduces` -/

theorem inP_of_manyOne {L₁ L₂ : List Bool → Prop} (h : ManyOneReduces L₁ L₂) (h2 : InP L₂) :
    InP L₁ := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨H, hH⟩ := h2
  have hc := BitEmit.compose (show Computes G.generate from ⟨G, rfl⟩) ⟨H, rfl⟩
  obtain ⟨K, hK⟩ := hc
  refine ⟨K, funext fun w => (congrFun hK w).trans ?_⟩
  rw [congrFun hH (G.generate w)]
  congr 1; exact Bool.eq_iff_iff.mpr (by simp [characteristic, hG w])

theorem inNP_of_manyOne {L₁ L₂ : List Bool → Prop} (h : ManyOneReduces L₁ L₂) (h2 : InNP L₂) :
    InNP L₁ := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨O, hO, hsat⟩ := h2
  obtain ⟨S, hS⟩ := sat_reduction ⟨O, hO, hsat⟩
  let p := G.queryClock
  let sPoly := S.queryClock.comp p
  let test (w : List Bool) (x : Transcript (sPoly.eval w.length)) : Bool :=
    (paddedCircuit (sPoly.eval w.length) (S.generate (G.generate w))).eval x
  have ht : Tests (fun a : (Σ w : List Bool, Transcript (sPoly.eval w.length)) => beforeInput a.1 a.2)
      (fun a => test a.1 a.2) := by
    obtain ⟨hw, hx⟩ := read_frame (w := fun a : (Σ w : List Bool, Transcript (sPoly.eval w.length)) => a.1)
      (r := fun a => List.ofFn a.2) (Writes.input _)
    exact evalSATWord_tests (hw.length.eval sPoly) hx
      ((hw.map ⟨G, rfl⟩).map ⟨S, rfl⟩)
  have hnp := UniformTwo.np_of_tests sPoly test ht
  convert hnp using 1
  funext w; apply propext
  rw [hG w, ← hS (G.generate w)]
  have hlen : (S.generate (G.generate w)).length ≤ sPoly.eval w.length :=
    (IndexedGenerator.output_length S _).trans
      (by simpa [sPoly, p] using nat_polynomial_eval_monotone S.queryClock (IndexedGenerator.output_length G w))
  have hb := padded_circuit_sat_bit (sPoly.eval w.length) (S.generate (G.generate w)) hlen
  have h1 : CircuitSATGeneratorTM.SAT (S.generate (G.generate w)) ↔
      answerBit (S.generate (G.generate w)) = true := by simp [answerBit]
  rw [h1, ← hb, circuit_sat_bit_true]

theorem inPNP_of_manyOne {L₁ L₂ : List Bool → Prop} (h : ManyOneReduces L₁ L₂) (h2 : InPNP L₂) :
    InPNP L₁ := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨O, hO, M, time, hM⟩ := h2
  obtain ⟨B, clock, hB⟩ := (Writes.from_function (show Computes G.generate from ⟨G, rfl⟩) id).thenOracle
    (n := List.length) (z := fun w => [characteristic L₁ w])
    X (time.comp G.queryClock) (fun _ => by simp)
    (fun w => by
      have heq : characteristic L₂ (G.generate w) = characteristic L₁ w :=
        Bool.eq_iff_iff.mpr (by simp [characteristic, hG w])
      rw [← heq]
      exact Returns.weaken (hM (G.generate w))
        (by simpa using nat_polynomial_eval_monotone time (IndexedGenerator.output_length G w)))
  exact ⟨O, hO, B, clock, hB⟩

theorem inSigmaTwo_of_manyOne {L₁ L₂ : List Bool → Prop} (h : ManyOneReduces L₁ L₂)
    (h2 : InSigmaTwo L₂) : InSigmaTwo L₁ := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨px, py, φ, hC, hiff⟩ := sigmaTwo_qbf h2
  let b := G.queryClock
  let px' := px.comp b
  let py' := py.comp b
  let test (w : List Bool) (x : Transcript (px'.eval w.length)) (y : Transcript (py'.eval w.length)) : Bool :=
    let u := G.generate w
    let x' : Transcript (px.eval u.length) :=
      fun i => x (i.castLE (by simpa [px', b] using nat_polynomial_eval_monotone px (IndexedGenerator.output_length G w)))
    let y' : Transcript (py.eval u.length) :=
      fun i => y (i.castLE (by simpa [py', b] using nat_polynomial_eval_monotone py (IndexedGenerator.output_length G w)))
    !((φ u).eval (Fin.append x' y'))
  refine UniformTwo.from_tests py' px' test ?_ ?_
  · let D := Σ w : List Bool, Transcript (px'.eval w.length) × Transcript (py'.eval w.length)
    let src := fun a : D => beforeInput (beforeInput a.1 a.2.1) a.2.2
    obtain ⟨hux, hy⟩ := read_frame (s := src) (w := fun a => beforeInput a.1 a.2.1)
      (r := fun a => List.ofFn a.2.2) (Writes.input src)
    obtain ⟨hw, hx⟩ := read_frame (w := fun a : D => a.1) (r := fun a => List.ofFn a.2.1) hux
    have hu := hw.map ⟨G, rfl⟩
    have hpx := hu.length.eval px
    have hpy := hu.length.eval py
    have hx' : Writes src (fun a => List.ofFn (fun i : Fin (px.eval (G.generate a.1).length) =>
        a.2.1 (i.castLE (by simpa [px', b] using nat_polynomial_eval_monotone px (IndexedGenerator.output_length G a.1))))) :=
      (hx.take hpx).eq fun a => by
        apply List.ext_getElem
        · simp [px', b]; exact nat_polynomial_eval_monotone px (IndexedGenerator.output_length G a.1)
        · intro i _ _; simp
    have hy' : Writes src (fun a => List.ofFn (fun i : Fin (py.eval (G.generate a.1).length) =>
        a.2.2 (i.castLE (by simpa [py', b] using nat_polynomial_eval_monotone py (IndexedGenerator.output_length G a.1))))) :=
      (hy.take hpy).eq fun a => by
        apply List.ext_getElem
        · simp [py', b]; exact nat_polynomial_eval_monotone py (IndexedGenerator.output_length G a.1)
        · intro i _ _; simp
    have hcode : Writes src (fun a => encodeCircuit (BooleanCircuit.ofFormula (φ (G.generate a.1)))) :=
      (((Writes.fixed src (unary 1)).append (hpx.add hpy).unary).append (hu.map hC)).eq fun a => by
        simp [encodeCircuit, encodeFields, BooleanCircuit.ofFormula, List.append_assoc,
          List.finRange_succ, List.finRange_zero, List.flatMap_cons, List.flatMap_nil]
    have hxy := (hx'.append hy').eq fun a => (list_ofFn_finAppend _ _).symm
    exact (evalCircuit_tests (hpx.add hpy) hxy hcode).not.same fun a => by
      have hrc := readCircuit_encode (BooleanCircuit.ofFormula (φ (G.generate a.1))) []
      rw [List.append_nil] at hrc
      simp only [hrc, BooleanCircuit.eval_ofFormula, test]
  · intro w
    rw [hG w, hiff (G.generate w)]
    have hleX : px.eval (G.generate w).length ≤ px'.eval w.length :=
      by simpa [px', b] using nat_polynomial_eval_monotone px (IndexedGenerator.output_length G w)
    have hleY : py.eval (G.generate w).length ≤ py'.eval w.length :=
      by simpa [py', b] using nat_polynomial_eval_monotone py (IndexedGenerator.output_length G w)
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨fun i => if h : i.val < px.eval (G.generate w).length then x ⟨i.val, h⟩ else false, fun y => ?_⟩
      simp only [test, Bool.not_eq_true']
      convert hx (fun i => y (i.castLE hleY)) using 2
      funext i; by_cases h : i.val < px.eval (G.generate w).length
      · rw [append_val_lt _ _ _ h, append_val_lt _ _ _ h]; simp [h]
      · rw [append_val_ge _ _ _ h, append_val_ge _ _ _ h]
    · rintro ⟨x, hx⟩
      refine ⟨fun i => x (i.castLE hleX), fun y => ?_⟩
      have h := hx (fun i => if h : i.val < py.eval (G.generate w).length then y ⟨i.val, h⟩ else false)
      simp only [test, Bool.not_eq_true'] at h
      convert h using 2
      funext i; by_cases h : i.val < px.eval (G.generate w).length
      · rw [append_val_lt _ _ _ h, append_val_lt _ _ _ h]
      · rw [append_val_ge _ _ _ h, append_val_ge _ _ _ h]
        simp [show i.val - px.eval (G.generate w).length < py.eval (G.generate w).length by omega]

theorem inPiTwo_of_manyOne {L₁ L₂ : List Bool → Prop} (h : ManyOneReduces L₁ L₂)
    (h2 : InPiTwo L₂) : InPiTwo L₁ := by
  obtain ⟨G, hG⟩ := h
  exact inSigmaTwo_of_manyOne ⟨G, fun w => not_congr (hG w)⟩ h2

theorem inSigmaThree_of_manyOne {L₁ L₂ : List Bool → Prop} (h : ManyOneReduces L₁ L₂)
    (h2 : InSigmaThree L₂) : InSigmaThree L₁ := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨px, py, pz, φ, hC, hiff⟩ := sigmaThree_qbf h2
  let b := G.queryClock
  let px' := px.comp b
  let py' := py.comp b
  let pz' := pz.comp b
  let test (w : List Bool) (x : Transcript (px'.eval w.length))
      (y : Transcript (py'.eval w.length)) (z : Transcript (pz'.eval w.length)) : Bool :=
    let u := G.generate w
    let x' : Transcript (px.eval u.length) :=
      fun i => x (i.castLE (by simpa [px', b] using nat_polynomial_eval_monotone px (IndexedGenerator.output_length G w)))
    let y' : Transcript (py.eval u.length) :=
      fun i => y (i.castLE (by simpa [py', b] using nat_polynomial_eval_monotone py (IndexedGenerator.output_length G w)))
    let z' : Transcript (pz.eval u.length) :=
      fun i => z (i.castLE (by simpa [pz', b] using nat_polynomial_eval_monotone pz (IndexedGenerator.output_length G w)))
    (φ u).eval (Fin.append x' (Fin.append y' z'))
  refine sigmaThree_of_tests px' py' pz' test ?_ ?_
  · let D := Σ w : List Bool, Transcript (px'.eval w.length) ×
      Transcript (py'.eval w.length) × Transcript (pz'.eval w.length)
    obtain ⟨hw, hx, hy, hz⟩ := read_packed (s := fun a : D =>
      PackFourTM.packed a.1 (List.ofFn a.2.1) (List.ofFn a.2.2.1) (List.ofFn a.2.2.2)) (Writes.input _)
    have hu := hw.map ⟨G, rfl⟩
    have hpx := hu.length.eval px
    have hpy := hu.length.eval py
    have hpz := hu.length.eval pz
    have hx' : Writes _ (fun a : D => List.ofFn (fun i : Fin (px.eval (G.generate a.1).length) =>
        a.2.1 (i.castLE (by simpa [px', b] using nat_polynomial_eval_monotone px (IndexedGenerator.output_length G a.1))))) :=
      (hx.take hpx).eq fun a => by
        apply List.ext_getElem
        · simp [px', b]; exact nat_polynomial_eval_monotone px (IndexedGenerator.output_length G a.1)
        · intro i _ _; simp
    have hy' : Writes _ (fun a : D => List.ofFn (fun i : Fin (py.eval (G.generate a.1).length) =>
        a.2.2.1 (i.castLE (by simpa [py', b] using nat_polynomial_eval_monotone py (IndexedGenerator.output_length G a.1))))) :=
      (hy.take hpy).eq fun a => by
        apply List.ext_getElem
        · simp [py', b]; exact nat_polynomial_eval_monotone py (IndexedGenerator.output_length G a.1)
        · intro i _ _; simp
    have hz' : Writes _ (fun a : D => List.ofFn (fun i : Fin (pz.eval (G.generate a.1).length) =>
        a.2.2.2 (i.castLE (by simpa [pz', b] using nat_polynomial_eval_monotone pz (IndexedGenerator.output_length G a.1))))) :=
      (hz.take hpz).eq fun a => by
        apply List.ext_getElem
        · simp [pz', b]; exact nat_polynomial_eval_monotone pz (IndexedGenerator.output_length G a.1)
        · intro i _ _; simp
    have hcode : Writes _ (fun a : D => encodeCircuit (BooleanCircuit.ofFormula (φ (G.generate a.1)))) :=
      (((Writes.fixed _ (unary 1)).append (hpx.add (hpy.add hpz)).unary).append (hu.map hC)).eq fun a => by
        simp [encodeCircuit, encodeFields, BooleanCircuit.ofFormula, List.append_assoc,
          List.finRange_succ, List.finRange_zero, List.flatMap_cons, List.flatMap_nil]
    have hxyz := (hx'.append ((hy'.append hz').eq fun a => (list_ofFn_finAppend _ _).symm)).eq
      fun a => (list_ofFn_finAppend _ _).symm
    exact (evalCircuit_tests (hpx.add (hpy.add hpz)) hxyz hcode).same fun a => by
      have hrc := readCircuit_encode (BooleanCircuit.ofFormula (φ (G.generate a.1))) []
      rw [List.append_nil] at hrc
      simp only [hrc, BooleanCircuit.eval_ofFormula, test]
  · intro w
    rw [hG w, hiff (G.generate w)]
    have hleX : px.eval (G.generate w).length ≤ px'.eval w.length :=
      by simpa [px', b] using nat_polynomial_eval_monotone px (IndexedGenerator.output_length G w)
    have hleY : py.eval (G.generate w).length ≤ py'.eval w.length :=
      by simpa [py', b] using nat_polynomial_eval_monotone py (IndexedGenerator.output_length G w)
    have hleZ : pz.eval (G.generate w).length ≤ pz'.eval w.length :=
      by simpa [pz', b] using nat_polynomial_eval_monotone pz (IndexedGenerator.output_length G w)
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨fun i => if h : i.val < px.eval (G.generate w).length then x ⟨i.val, h⟩ else false, fun y => ?_⟩
      obtain ⟨z, hz⟩ := hx (fun i => y (i.castLE hleY))
      refine ⟨fun i => if h : i.val < pz.eval (G.generate w).length then z ⟨i.val, h⟩ else false, ?_⟩
      dsimp [test]
      convert hz using 2
      funext i; by_cases h1 : i.val < px.eval (G.generate w).length
      · simp [Fin.append, Fin.addCases, h1]
      · by_cases h2 : i.val - px.eval (G.generate w).length < py.eval (G.generate w).length
        · simp [Fin.append, Fin.addCases, h1, h2]
        · have h3 : i.val - px.eval (G.generate w).length - py.eval (G.generate w).length < pz.eval (G.generate w).length := by omega
          simp [Fin.append, Fin.addCases, h1, h2, h3]
    · rintro ⟨x, hx⟩
      refine ⟨fun i => x (i.castLE hleX), fun y => ?_⟩
      obtain ⟨z, hz⟩ := hx (fun i => if h : i.val < py.eval (G.generate w).length then y ⟨i.val, h⟩ else false)
      refine ⟨fun i => z (i.castLE hleZ), ?_⟩
      dsimp [test] at hz
      convert hz using 2
      funext i; by_cases h1 : i.val < px.eval (G.generate w).length
      · simp [Fin.append, Fin.addCases, h1]
      · by_cases h2 : i.val - px.eval (G.generate w).length < py.eval (G.generate w).length
        · simp [Fin.append, Fin.addCases, h1, h2]
        · simp [Fin.append, Fin.addCases, h1, h2]

/-! ### 6. Post-composing a `BitOracleTime.Machine` with a `Generator` (no `Clean` required) -/

namespace PostCompose

variable (A : Machine) (G : Generator)

inductive Stack where
  | first (k : A.base.K)
  | rev
  | second (k : G.machine.K)

instance : DecidableEq (Stack A G) :=
  letI := A.base.kDecidableEq
  letI := G.machine.kDecidableEq
  fun x y => match x, y with
    | .first a, .first b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (by cases e; rfl))
    | .rev, .rev => isTrue rfl
    | .second a, .second b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (by cases e; rfl))
    | .first _, .rev | .first _, .second _ | .rev, .first _ | .rev, .second _
    | .second _, .first _ | .second _, .rev => isFalse (by intro e; cases e)

instance : Fintype (Stack A G) :=
  letI := A.base.kFin
  letI := G.machine.kFin
  letI : DecidableEq (Stack A G) := inferInstance
  Fintype.ofEquiv (A.base.K ⊕ Unit ⊕ G.machine.K)
    { toFun := fun | .inl k => .first k | .inr (.inl ()) => .rev | .inr (.inr k) => .second k
      invFun := fun | .first k => .inl k | .rev => .inr (.inl ()) | .second k => .inr (.inr k)
      left_inv := fun | .inl _ | .inr (.inl ()) | .inr (.inr _) => rfl
      right_inv := fun | .first _ | .rev | .second _ => rfl }

def Alphabet : Stack A G → Type
  | .first k => A.base.Γ k
  | .rev => Bool
  | .second k => G.machine.Γ k

inductive Label where
  | first (l : A.base.Λ)
  | toRev
  | toSecond
  | second (l : G.machine.Λ)

instance : Fintype (Label A G) :=
  letI := A.base.ΛFin
  letI := G.machine.ΛFin
  Fintype.ofEquiv (A.base.Λ ⊕ Bool ⊕ G.machine.Λ)
    { toFun := fun | .inl l => .first l | .inr (.inl false) => .toRev
                   | .inr (.inl true) => .toSecond | .inr (.inr l) => .second l
      invFun := fun | .first l => .inl l | .toRev => .inr (.inl false)
                    | .toSecond => .inr (.inl true) | .second l => .inr (.inr l)
      left_inv := fun | .inl _ | .inr (.inl false) | .inr (.inl true) | .inr (.inr _) => rfl
      right_inv := fun | .first _ | .toRev | .toSecond | .second _ => rfl }

abbrev Reg := A.base.σ ⊕ Option Bool ⊕ G.machine.σ

def p1 : StackPhaseLink.Phase A.base.Γ A.base.Λ A.base.σ (Alphabet A G) (Label A G) (Reg A G) where
  slot := .first
  alphabet _ := rfl
  load := fun | .inl r => r | _ => A.base.initialState
  save := .inl
  label := .first
  stop := .toRev

def p2 : StackPhaseLink.Phase G.machine.Γ G.machine.Λ G.machine.σ (Alphabet A G) (Label A G) (Reg A G) where
  slot := .second
  alphabet _ := rfl
  load := fun | .inr (.inr r) => r | _ => G.machine.initialState
  save r := .inr (.inr r)
  label := .second
  stop := .toRev -- never reached; we override halt below

def liftSecond : TM2.Stmt G.machine.Γ G.machine.Λ G.machine.σ →
    TM2.Stmt (Alphabet A G) (Label A G) (Reg A G)
  | .push k f q => .push (.second k) (fun r => f ((p2 A G).load r)) (liftSecond q)
  | .peek k f q => .peek (.second k) (fun r b => (p2 A G).save (f ((p2 A G).load r) b)) (liftSecond q)
  | .pop k f q => .pop (.second k) (fun r b => (p2 A G).save (f ((p2 A G).load r) b)) (liftSecond q)
  | .load f q => .load (fun r => (p2 A G).save (f ((p2 A G).load r))) (liftSecond q)
  | .branch f a b => .branch (fun r => f ((p2 A G).load r)) (liftSecond a) (liftSecond b)
  | .goto f => .goto fun r => .second (f ((p2 A G).load r))
  | .halt => .halt

def instructions : Label A G → TM2.Stmt (Alphabet A G) (Label A G) (Reg A G)
  | .first l => StackPhaseLink.code (p1 A G) (A.base.m l)
  | .toRev =>
    .pop (.first A.base.k₁) (fun _ b => .inr (.inl (b.map A.outputAlphabet)))
      (.branch (fun | .inr (.inl (some _)) => true | _ => false)
        (.push .rev (fun | .inr (.inl (some b)) => b | _ => false)
          (.load (fun _ => .inr (.inl none)) (.goto fun _ => .toRev)))
        (.load (fun _ => .inr (.inl none)) (.goto fun _ => .toSecond)))
  | .toSecond =>
    .pop .rev (fun _ b => .inr (.inl b))
      (.branch (fun | .inr (.inl (some _)) => true | _ => false)
        (.push (.second G.machine.k₀) (fun | .inr (.inl (some b)) => cast G.inputBool.symm b | _ => cast G.inputBool.symm false)
          (.load (fun _ => .inr (.inl none)) (.goto fun _ => .toSecond)))
        (.load (fun _ => .inr (.inr G.machine.initialState)) (.goto fun _ => .second G.machine.main)))
  | .second l => liftSecond A G (G.machine.m l)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
def machine : Machine where
  base := {
    K := Stack A G
    k₀ := .first A.base.k₀
    k₁ := .second G.machine.k₁
    Γ := Alphabet A G
    Λ := Label A G
    main := .first A.base.main
    σ := Reg A G
    initialState := .inl A.base.initialState
    Γk₀Fin := A.base.Γk₀Fin
    m := instructions A G }
  inputAlphabet := A.inputAlphabet
  outputAlphabet := Equiv.cast G.outputBool
  queryStack := .first A.queryStack
  queryAlphabet := A.queryAlphabet
  calls := fun | .first l => A.calls l | _ => false
  resume := fun
    | .first l, b => StackPhaseLink.code (p1 A G) (A.resume l b)
    | _, _ => .halt

private def bank (t1 : ∀ k, List (A.base.Γ k)) (rv : List Bool) (t2 : ∀ k, List (G.machine.Γ k)) :
    ∀ k, List (Alphabet A G k)
  | .first k => t1 k
  | .rev => rv
  | .second k => t2 k

private theorem step1 (O : List Bool → Bool) {a b : A.base.Cfg} (h : A.step O a = some b) :
    (machine A G).step O (StackPhaseLink.image (p1 A G) (fun _ => []) a) =
      some (StackPhaseLink.image (p1 A G) (fun _ => []) b) := by
  have hinj : Function.Injective (p1 A G).slot := fun _ _ e => by cases e; rfl
  rcases a with ⟨l, r, stk⟩
  cases l with
  | none => cases h
  | some l =>
    cases hc : A.calls l with
    | false =>
      have hb : A.base.step ⟨some l, r, stk⟩ = some b := by
        dsimp only [Machine.step] at h; rw [hc] at h; exact h
      dsimp only [Machine.step, machine, StackPhaseLink.image, Option.elim_some, p1]
      rw [hc]
      exact StackPhaseLink.embed_step (p1 A G) hinj (fun _ => rfl) (fun _ => [])
        A.base.m (instructions A G) (fun _ => rfl) hb
    | true =>
      have hq : ((StackPhaseLink.place (p1 A G) (fun _ => []) stk) ((p1 A G).slot A.queryStack)).map A.queryAlphabet =
          (stk A.queryStack).map A.queryAlphabet := by
        rw [StackPhaseLink.place_here (p1 A G) hinj]; rfl
      dsimp only [Machine.step] at h; rw [hc] at h
      have h' : TM2.stepAux (A.resume l (O ((stk A.queryStack).map A.queryAlphabet))) r stk = b :=
        Option.some.inj h
      rw [← h']
      dsimp only [Machine.step, machine, StackPhaseLink.image, Option.elim_some, p1]
      rw [hc]
      change some (TM2.stepAux (StackPhaseLink.code (p1 A G) (A.resume l
        (O (((StackPhaseLink.place (p1 A G) (fun _ => []) stk) ((p1 A G).slot A.queryStack)).map A.queryAlphabet)))) _ _) = _
      rw [hq]
      exact congrArg some (StackPhaseLink.code_aux (p1 A G) hinj (fun _ => rfl) _ _ _ _)

private theorem lift2_aux (t1 : ∀ k, List (A.base.Γ k)) (q : TM2.Stmt G.machine.Γ G.machine.Λ G.machine.σ)
    (r : G.machine.σ) (t2 : ∀ k, List (G.machine.Γ k)) :
    TM2.stepAux (liftSecond A G q) (.inr (.inr r)) (bank A G t1 [] t2) =
      let c := TM2.stepAux q r t2
      ⟨c.l.map .second, .inr (.inr c.var), bank A G t1 [] c.stk⟩ := by
  induction q generalizing r t2 with
  | push k f q ih =>
    have hu : @Function.update (Stack A G) (fun s => List (Alphabet A G s)) _
        (bank A G t1 [] t2) (.second k) (f r :: t2 k) =
        bank A G t1 [] (Function.update t2 k (f r :: t2 k)) := by
      funext s; cases s with
      | second j =>
        dsimp only [Function.update, bank]
        by_cases hj : j = k
        · subst hj; simp; rfl
        · simp [hj, show ¬ (Stack.second (A := A) (G := G) j = .second k) by intro e; exact hj (by cases e; rfl)]; rfl
      | first _ | rev => dsimp only [Function.update, bank]; simp; rfl
    simp only [liftSecond, TM2.stepAux, p2]
    exact (congrArg (TM2.stepAux (liftSecond A G q) (.inr (.inr r))) hu).trans (ih r _)
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have hu : @Function.update (Stack A G) (fun s => List (Alphabet A G s)) _
        (bank A G t1 [] t2) (.second k) (t2 k).tail =
        bank A G t1 [] (Function.update t2 k (t2 k).tail) := by
      funext s; cases s with
      | second j =>
        dsimp only [Function.update, bank]
        by_cases hj : j = k
        · subst hj; simp; rfl
        · simp [hj, show ¬ (Stack.second (A := A) (G := G) j = .second k) by intro e; exact hj (by cases e; rfl)]; rfl
      | first _ | rev => dsimp only [Function.update, bank]; simp; rfl
    simp only [liftSecond, TM2.stepAux, p2]
    exact (congrArg (TM2.stepAux (liftSecond A G q) (.inr (.inr _))) hu).trans (ih _ _)
  | load f q ih => exact ih _ _
  | branch f a b ha hb => cases hf : f r <;> simp [liftSecond, TM2.stepAux, p2, hf, ha, hb]
  | goto f => rfl
  | halt => rfl

private def one_step (O : List Bool → Bool) {x y : (machine A G).base.Cfg}
    (h : (machine A G).step O x = some y) :
    EvalsToInTime ((machine A G).step O) x (some y) 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private theorem toRev_run (O : List Bool → Bool) (t1 : ∀ k, List (A.base.Γ k))
    (xs : List (A.base.Γ A.base.k₁)) (rv : List Bool) :
    Nonempty (EvalsToInTime ((machine A G).step O)
      ⟨some .toRev, .inr (.inl none), bank A G (Function.update t1 A.base.k₁ xs) rv (fun _ => [])⟩
      (some ⟨some .toSecond, .inr (.inl none),
        bank A G (Function.update t1 A.base.k₁ []) ((xs.map A.outputAlphabet).reverse ++ rv) (fun _ => [])⟩)
      (xs.length + 1)) := by
  induction xs generalizing rv with
  | nil =>
    refine ⟨⟨⟨1, ?_⟩, le_rfl⟩⟩
    change some (TM2.stepAux (instructions A G .toRev) (.inr (.inl none)) _) = some _
    simp [instructions, TM2.stepAux, bank]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s; cases s with
    | first k => by_cases hk : k = A.base.k₁ <;> [ (subst hk; simp [bank, Function.update]; rfl); (simp [hk, bank, Function.update]; rfl) ]
    | rev | second _ => simp [bank, Function.update]; rfl
  | cons x xs ih =>
    have hs : (machine A G).step O
        ⟨some .toRev, .inr (.inl none), bank A G (Function.update t1 A.base.k₁ (x :: xs)) rv (fun _ => [])⟩ =
        some ⟨some .toRev, .inr (.inl none),
          bank A G (Function.update t1 A.base.k₁ xs) (A.outputAlphabet x :: rv) (fun _ => [])⟩ := by
      change some (TM2.stepAux (instructions A G .toRev) (.inr (.inl none)) _) = some _
      simp [instructions, TM2.stepAux, bank]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s; cases s with
      | first k => by_cases hk : k = A.base.k₁ <;> [ (subst hk; simp [bank, Function.update]; rfl); (simp [hk, bank, Function.update]; rfl) ]
      | rev | second _ => simp [bank, Function.update]; rfl
    obtain ⟨h⟩ := ih (A.outputAlphabet x :: rv)
    have ht := EvalsToInTime.trans ((machine A G).step O) 1 (xs.length + 1) _ _ _ (one_step A G O hs) h
    rw [List.map_cons, List.reverse_cons, List.append_assoc]
    exact ⟨⟨ht.toEvalsTo, ht.steps_le_m.trans (by simp)⟩⟩

private theorem toSecond_run (O : List Bool → Bool) (t1 : ∀ k, List (A.base.Γ k))
    (rv : List Bool) (dst : List (G.machine.Γ G.machine.k₀)) :
    Nonempty (EvalsToInTime ((machine A G).step O)
      ⟨some .toSecond, .inr (.inl none), bank A G t1 rv (Function.update (fun _ => []) G.machine.k₀ dst)⟩
      (some ⟨some (.second G.machine.main), .inr (.inr G.machine.initialState),
        bank A G t1 [] (Function.update (fun _ => []) G.machine.k₀ (rv.reverse.map (cast G.inputBool.symm) ++ dst))⟩)
      (rv.length + 1)) := by
  induction rv generalizing dst with
  | nil =>
    refine ⟨⟨⟨1, ?_⟩, le_rfl⟩⟩
    change some (TM2.stepAux (instructions A G .toSecond) (.inr (.inl none)) _) = some _
    simp [instructions, TM2.stepAux, bank]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s; cases s with
    | first k => by_cases hk : k = A.base.k₁ <;> [ (subst hk; simp [bank, Function.update]; rfl); (simp [bank, Function.update]; rfl) ]
    | rev | second _ => simp [bank, Function.update]; rfl
  | cons b rv ih =>
    have hs : (machine A G).step O
        ⟨some .toSecond, .inr (.inl none), bank A G t1 (b :: rv) (Function.update (fun _ => []) G.machine.k₀ dst)⟩ =
        some ⟨some .toSecond, .inr (.inl none),
          bank A G t1 rv (Function.update (fun _ => []) G.machine.k₀ (cast G.inputBool.symm b :: dst))⟩ := by
      change some (TM2.stepAux (instructions A G .toSecond) (.inr (.inl none)) _) = some _
      simp [instructions, TM2.stepAux, bank]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s; cases s with
      | second k => by_cases hk : k = G.machine.k₀ <;> [ (subst hk; simp [bank, Function.update]; rfl); (simp [hk, bank, Function.update]; rfl) ]
      | rev | first _ => simp [bank, Function.update]; rfl
    obtain ⟨h⟩ := ih (cast G.inputBool.symm b :: dst)
    have ht := EvalsToInTime.trans ((machine A G).step O) 1 (rv.length + 1) _ _ _ (one_step A G O hs) h
    rw [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc]
    exact ⟨⟨ht.toEvalsTo, ht.steps_le_m.trans (by simp)⟩⟩

theorem returns {O : List Bool → Bool} {x mid : List Bool} {t : Nat}
    (h : Returns A O x mid t) :
    Returns (machine A G) O x (G.generate mid) (t + G.clock.eval mid.length + 2 * mid.length + 2) := by
  obtain ⟨c, hcRun, hhalt, hout⟩ := h
  obtain ⟨r1⟩ := map_timed_run (StackPhaseLink.image (p1 A G) (fun _ => [])) (fun _ _ => step1 A G O) hcRun
  have hinit : StackPhaseLink.image (p1 A G) (fun _ => []) (initial A x) = initial (machine A G) x := by
    unfold StackPhaseLink.image initial initList
    congr 1; funext s; cases s with
    | first k =>
      have hp := StackPhaseLink.place_here (p1 A G) (fun _ _ e => by cases e; rfl)
        (fun _ => []) (initList A.base (x.map A.inputAlphabet.symm)).stk k
      refine hp.trans ?_
      dsimp [StackPhaseLink.encodeTape, initList, machine, Function.update]
      by_cases hk : k = A.base.k₀ <;> simp [hk] <;> rfl
    | _ =>
      rw [StackPhaseLink.place_other (p1 A G) (fun _ => []) _ _ (by rintro ⟨_, e⟩; cases e)]
      simp [machine]
  rw [hinit] at r1
  -- note register at `.toRev` is `.inl c.var`; add 1 dummy load? Wait: `toRev` ignores register!
  -- Actually `toRev_run` expects register `.inr (.inl none)`; let's match by proving `toRev` step from any `r`.
  have hinj : Function.Injective (p1 A G).slot := fun _ _ e => by cases e; rfl
  have hplace : StackPhaseLink.place (p1 A G) (fun _ => []) c.stk =
      bank A G (Function.update c.stk A.base.k₁ (c.stk A.base.k₁)) [] (fun _ => []) := by
    funext s; cases s with
    | first k =>
      exact (StackPhaseLink.place_here (p1 A G) hinj (fun _ => []) c.stk k).trans
        (by dsimp [StackPhaseLink.encodeTape, bank]; rw [Function.update_eq_self]; rfl)
    | rev | second _ =>
      exact StackPhaseLink.place_other (p1 A G) (fun _ => []) _ _ (by rintro ⟨_, e⟩; cases e)
  have hrev_any : ∀ reg, Nonempty (EvalsToInTime ((machine A G).step O)
      ⟨some .toRev, reg, bank A G (Function.update c.stk A.base.k₁ (c.stk A.base.k₁)) [] (fun _ => [])⟩
      (some ⟨some .toSecond, .inr (.inl none),
        bank A G (Function.update c.stk A.base.k₁ []) mid.reverse (fun _ => [])⟩)
      (mid.length + 1)) := by
    intro reg
    cases hxs : c.stk A.base.k₁ with
    | nil =>
      have hm : mid = [] := by rw [← hout, hxs]; rfl
      subst hm
      refine ⟨⟨⟨1, ?_⟩, le_rfl⟩⟩
      change some (TM2.stepAux (instructions A G .toRev) reg _) = some _
      simp [instructions, TM2.stepAux, bank]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s; cases s with
      | first k => by_cases hk : k = A.base.k₁ <;> [ (subst hk; simp [bank, Function.update]; rfl); (simp [hk, bank, Function.update]; rfl) ]
      | rev | second _ => simp [bank, Function.update]; rfl
    | cons x xs =>
      have hml : (x :: xs).length = mid.length := by rw [← hout, hxs, List.length_map]
      have hs : (machine A G).step O
          ⟨some .toRev, reg, bank A G (Function.update c.stk A.base.k₁ (x :: xs)) [] (fun _ => [])⟩ =
          some ⟨some .toRev, .inr (.inl none),
            bank A G (Function.update c.stk A.base.k₁ xs) [A.outputAlphabet x] (fun _ => [])⟩ := by
        change some (TM2.stepAux (instructions A G .toRev) reg _) = some _
        simp [instructions, TM2.stepAux, bank]
        apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s; cases s with
        | first k => by_cases hk : k = A.base.k₁ <;> [ (subst hk; simp [bank, Function.update]; rfl); (simp [hk, bank, Function.update]; rfl) ]
        | rev | second _ => simp [bank, Function.update]; rfl
      obtain ⟨h⟩ := toRev_run A G O c.stk xs [A.outputAlphabet x]
      have ht := EvalsToInTime.trans ((machine A G).step O) 1 (xs.length + 1) _ _ _ (one_step A G O hs) h
      have hrev : (xs.map A.outputAlphabet).reverse ++ [A.outputAlphabet x] = mid.reverse := by
        rw [← hout, hxs]; simp
      rw [hrev] at ht
      exact ⟨⟨ht.toEvalsTo, ht.steps_le_m.trans (by rw [← hml]; simp)⟩⟩
  obtain ⟨r2⟩ := hrev_any (.inl c.var)
  have hmidCfg : StackPhaseLink.image (p1 A G) (fun _ => []) c =
      ⟨some .toRev, .inl c.var, bank A G (Function.update c.stk A.base.k₁ (c.stk A.base.k₁)) [] (fun _ => [])⟩ := by
    rcases c with ⟨lc, vc, sc⟩; cases hhalt; exact congrArg _ hplace
  rw [hmidCfg] at r1
  obtain ⟨r3⟩ := toSecond_run A G O (Function.update c.stk A.base.k₁ []) mid.reverse []
  have hblank : Function.update (fun k => ([] : List (G.machine.Γ k))) G.machine.k₀ [] = fun _ => [] :=
    Function.update_eq_self _ _
  rw [hblank, List.reverse_reverse, List.append_nil, List.length_reverse] at r3
  have hcast : mid.map (cast G.inputBool.symm) = cast (congrArg List G.inputBool.symm) mid := by
    exact BitOracleAppendInput.map_asTape G.inputBool mid
  rw [hcast] at r3
  obtain ⟨gRun⟩ := G.runs mid
  have hr4 := map_timed_run (f := G.machine.step) (g := (machine A G).step O)
    (fun d : G.machine.Cfg =>
      (⟨d.l.map .second, .inr (.inr d.var), bank A G (Function.update c.stk A.base.k₁ []) [] d.stk⟩ : (machine A G).base.Cfg))
    (fun a b hab => by
      rcases a with ⟨la, ra, sa⟩; cases la with
      | none => cases hab
      | some la =>
        have hba : b = TM2.stepAux (G.machine.m la) ra sa := (Option.some.inj hab).symm
        subst hba
        exact congrArg some (lift2_aux A G (Function.update c.stk A.base.k₁ []) (G.machine.m la) ra sa)) ⟨gRun⟩
  obtain ⟨r4⟩ := hr4
  have hmidG : (⟨Option.map Label.second (initList G.machine (cast (congrArg List G.inputBool.symm) mid)).l,
      Sum.inr (Sum.inr (initList G.machine (cast (congrArg List G.inputBool.symm) mid)).var),
      bank A G (Function.update c.stk A.base.k₁ []) []
        (initList G.machine (cast (congrArg List G.inputBool.symm) mid)).stk⟩ : (machine A G).base.Cfg) =
      ⟨some (.second G.machine.main), .inr (.inr G.machine.initialState),
        bank A G (Function.update c.stk A.base.k₁ []) []
          (Function.update (fun _ => []) G.machine.k₀ (cast (congrArg List G.inputBool.symm) mid))⟩ := by
    apply congrArg (TM2.Cfg.mk _ _)
    funext s; cases s with
    | first _ | rev => rfl
    | second k => dsimp [bank, initList, Function.update]; split_ifs with hk <;> (try subst hk) <;> rfl
  rw [hmidG] at r4
  have r12 := EvalsToInTime.trans _ t (mid.length + 1) _ _ _ r1 r2
  have r123 := EvalsToInTime.trans _ _ (mid.length + 1) _ _ _ r12 r3
  have r1234 := EvalsToInTime.trans _ _ (G.clock.eval mid.length) _ _ _ r123 r4
  refine ⟨_, ⟨⟨r1234.toEvalsTo, r1234.steps_le_m.trans (by omega)⟩⟩, rfl, ?_⟩
  change ((haltList G.machine (cast (congrArg List G.outputBool.symm) (G.generate mid))).stk G.machine.k₁).map
    (Equiv.cast G.outputBool) = G.generate mid
  rw [BitMachineCompose.halt_at]
  have hcb : ∀ {α : Type} (e : α = Bool) (xs : List Bool),
      (cast (congrArg List e.symm) xs).map (Equiv.cast e) = xs := by rintro _ rfl xs; simp
  exact hcb G.outputBool _

end PostCompose

theorem postCompose_returns (A : Machine) (G : Generator) {O : List Bool → Bool}
    {x mid : List Bool} {t : Nat} (h : Returns A O x mid t) :
    Returns (PostCompose.machine A G) O x (G.generate mid)
      (t + G.clock.eval mid.length + 2 * mid.length + 2) :=
  PostCompose.returns A G h

/-! ### 7. Adaptive `n`-round oracle fold (implemented cleanly via `OracleFold` TM2) -/

/-! ### 8. Finite-cutoff elimination for `InP`, `InPNP`, `InBPP`, `InBPPNP` -/

theorem inP_of_eventually {L : List Bool → Prop} (cut : Nat) (G : Generator)
    (h : ∀ w : List Bool, cut ≤ w.length → G.generate w = [characteristic L w]) : InP L := by
  obtain ⟨H, hH⟩ := computes_patchFinite cut (characteristic L) (show Computes G.generate from ⟨G, rfl⟩)
  refine ⟨H, funext fun w => (congrFun hH w).trans ?_⟩
  by_cases hw : w.length < cut
  · simp [hw]
  · simp [hw, h w (by omega)]

theorem inBPP_of_eventually {L : List Bool → Prop} (cut : Nat) (G : Generator) (coins : Polynomial Nat)
    (h : ∀ w : List Bool, cut ≤ w.length →
      ∃ out : Transcript (coins.eval w.length) → Bool,
        (∀ t, G.generate (beforeInput w t) = [out t]) ∧
        3 * eventCount (Transcript (coins.eval w.length)) (fun t => out t ≠ characteristic L w) ≤
          Fintype.card (Transcript (coins.eval w.length))) : InBPP L := by
  let shortOut : List Bool → List Bool := fun w => if w.length < cut then [characteristic L w] else []
  have hshort : Computes shortOut :=
    computes_patchFinite cut (characteristic L) (constant [])
  let D := Σ w : List Bool, Transcript (coins.eval w.length)
  have ht : Writes (fun u : List Bool => u) (fun u =>
      let l := (indexOnes.apply false u).length
      let w := (u.drop (l + 1)).take l
      if l < cut then [characteristic L w] else G.generate u) := by
    let idW := Writes.input (id : List Bool → List Bool)
    have hl := idW.ones
    have hw := (idW.drop (hl.add (Counts.constant _ 1))).take hl
    have hlt := hl.lt (Counts.constant _ cut)
    exact (Writes.branch hlt (hw.map hshort) (idW.map ⟨G, rfl⟩)).eq fun u => by
      simp only [id, decide_eq_true_eq]
      split_ifs with h1
      · have hlen : ((u.drop ((indexOnes.apply false u).length + 1)).take
            (indexOnes.apply false u).length).length < cut :=
          (List.length_take_le _ _).trans_lt h1
        simp only [shortOut, hlen, ↓reduceIte]
      · rfl
  obtain ⟨H, hH⟩ := ht
  refine ⟨H, coins, fun w => ?_⟩
  have hHeq (t : Transcript (coins.eval w.length)) :
      H.generate (beforeInput w t) =
        if w.length < cut then [characteristic L w] else G.generate (beforeInput w t) := by
    have := hH (beforeInput w t)
    simpa [beforeInput, frame, List.append_assoc, first_ones, List.drop_left' (unary_length _)] using this
  by_cases hw : w.length < cut
  · refine ⟨fun _ => characteristic L w, fun t => by simp [hHeq t, hw], by simp [eventCount]⟩
  · obtain ⟨out, hout, herr⟩ := h w (by omega)
    exact ⟨out, fun t => by simp [hHeq t, hw, hout t], herr⟩

/-- Lift an eventual `P^NP` algorithm with SAT oracle directly via `BitOracleFinite.machine`. -/
theorem inPNP_of_eventually_sat {L : List Bool → Prop} (cut : Nat)
    (M : Machine) (time : Polynomial Nat)
    (h : ∀ w : List Bool, cut ≤ w.length →
      Returns M answerBit (frame w []) [characteristic L w] (time.eval w.length)) : InPNP L := by
  let B := BitOracleFinite.machine M L cut
  have hB : ∀ w : List Bool, Returns B answerBit (frame w []) [characteristic L w] ((time + C 2).eval w.length) := by
    intro w
    have h0 : frame w [] = beforeInput w (fun _ : Fin ((0 : Polynomial Nat).eval w.length) => false) := by
      simp [beforeInput]
    rw [eval_add, eval_C]
    by_cases hcut : cut ≤ w.length
    · obtain ⟨c, ran, halt, out⟩ := h w hcut
      obtain ⟨log, tr⟩ := TraceWithin.of_run M.queryAt ran
      obtain ⟨c', tr', halt', out'⟩ := BitOracleFinite.long_trace M L cut answerBit w hcut
        (fun _ : Fin ((0 : Polynomial Nat).eval w.length) => false) (time.eval w.length) log
        (characteristic L w) ⟨c, h0 ▸ tr, halt, out⟩
      rw [h0]; exact ⟨c', tr'.to_run, halt', out'⟩
    · obtain ⟨c', tr', halt', out'⟩ := BitOracleFinite.short_trace M L cut answerBit w (by omega)
        (fun _ : Fin ((0 : Polynomial Nat).eval w.length) => false) (time.eval w.length)
      rw [h0]; exact ⟨c', tr'.to_run, halt', out'⟩
  obtain ⟨F, clock, hF⟩ := (Writes.from_function
    (show Computes (fun w => frame w []) from (mkFrame (Writes.input id) (Writes.fixed id [])).computes) id).thenOracle
    (n := List.length) (z := fun w => [characteristic L w]) X (time + C 2) (fun _ => by simp) hB
  exact ⟨CircuitSATGeneratorTM.SAT, sat_in_np, F, clock, hF⟩

theorem inPNP_of_eventually {L : List Bool → Prop} (cut : Nat) (O : List Bool → Prop) (hO : InNP O)
    (M : Machine) (time : Polynomial Nat)
    (h : ∀ w : List Bool, cut ≤ w.length →
      Returns M (characteristic O) w [characteristic L w] (time.eval w.length)) : InPNP L := by
  let s := fun w : List Bool => frame w []
  have hun : Writes s id :=
    (read_frame (s := s) (w := id) (r := fun _ => []) (Writes.input s)).1
  obtain ⟨g, hg⟩ := hun
  let M' := front g M
  let t' := g.clock.comp (X + 1 + X) + time + C 2 * X + C 4
  have hM' (w : List Bool) (t : Transcript ((0 : Polynomial Nat).eval w.length)) (hw : cut ≤ w.length) :
      Returns M' (characteristic O) (beforeInput w t) [characteristic L w] (t'.eval w.length) := by
    have h0 : beforeInput w t = frame w [] := by simp [beforeInput]
    rw [h0]
    refine ((h w hw).front g (hg w)).weaken ?_
    simp [t', s, frame, unary_length]
  obtain ⟨A, tA, hsub⟩ := replace_random_tapes hO M' 0 t'
  refine inPNP_of_eventually_sat cut A tA fun w hw => ?_
  have h0 : frame w [] = beforeInput w (fun _ : Fin ((0 : Polynomial Nat).eval w.length) => false) := by
    simp [beforeInput]
  rw [h0]
  exact hsub w _ _ (hM' w _ hw)

theorem inBPPNP_of_eventually {L : List Bool → Prop} (h : EventuallyDecideNP L) : InBPPNP L :=
  bpp_np_iff_sat.mpr ((BitOracleFinite.adaptive_iff L).mp (eventual_np_iff_sat.mp h))

end NPOracle.SemanticGraph
