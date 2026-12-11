import Paper.RankPlanCircuitModel
import Paper.RankPlanGen
import Theoretical.Hierarchy.Toda.TodaClock
import Theoretical.Hierarchy.Toda.TodaFiniteControl
import Theoretical.Machines.SAT.RawSATBatchTimedReply
import Theoretical.Hierarchy.Advice.UniformLowerClock
import Theoretical.Hierarchy.Advice.BoundedFanInCompiler

namespace NPOracle.RankPlanCircuit

open Turing StateTransition Polynomial BoundedTM2 LayeredBooleanCircuit
  LocalArithmetization LocalArithmetization.BoundedFanInCompiler
  RankPlanGen RankTruncation RankCutPlan ThresholdEncoding SATQueryCertificate
  RawSATBatch BitEmit TodaExistential.Timed

/-! ### Bounded-fan-in lowering of `WordCircuit` and `BatchOracleCircuit` -/

private theorem lowerPrefix_indep_output {n g : Nat}
    (gate : (i : Fin g) → UnboundedFormula (Fin (n + i.val)))
    (o₁ o₂ : Fin (n + g)) (k : Nat) (hk : k ≤ g) :
    lowerPrefix ⟨g, gate, o₁⟩ k hk = lowerPrefix ⟨g, gate, o₂⟩ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold lowerPrefix
    have hprev := ih (Nat.le_of_succ_le hk)
    dsimp only
    rw [hprev]

private theorem lowered_wire_eval {n g : Nat}
    (gate : (i : Fin g) → UnboundedFormula (Fin (n + i.val)))
    (o w : Fin (n + g)) (x : Transcript n) :
    let pre := lowerPrefix ⟨g, gate, o⟩ g le_rfl
    (BooleanCircuit.mk pre.built.count (fun i => (pre.built.gate i).formula) (pre.wire w)).eval x =
      (BooleanCircuit.mk g gate w).eval x := by
  dsimp only
  have h := lower_circuit_eval ⟨g, gate, w⟩ x
  unfold lowerCircuit GateCircuit.toCircuit at h
  dsimp only at h
  rwa [lowerPrefix_indep_output gate w o g le_rfl] at h

theorem wordCircuit_lower_eval {n width : Nat} (C : WordCircuit n width) (x : Transcript n) :
    C.lower.eval x = C.eval x := by
  cases width with
  | zero => rfl
  | succ width =>
    unfold WordGateCircuit.eval WordGateCircuit.toWordCircuit WordCircuit.eval WordCircuit.lower
    dsimp only
    congr 1
    funext j
    have hp := lowered_wire_eval C.gate (C.posWire ⟨0, Nat.succ_pos _⟩) (C.posWire j) x
    have hn := lowered_wire_eval C.gate (C.posWire ⟨0, Nat.succ_pos _⟩) (C.negWire j) x
    unfold WordCircuit.posCircuit WordCircuit.negCircuit
    dsimp only at hp hn ⊢
    rw [hp, hn]

theorem wordCircuit_lower_gateCount {n width : Nat} (C : WordCircuit n width) :
    C.lower.gateCount ≤ 3 * C.formulaNodes := by
  cases width with
  | zero => simp [WordCircuit.lower]
  | succ width =>
    exact lower_circuit_gate_count (C.posCircuit ⟨0, Nat.succ_pos _⟩)

theorem batchOracleCircuit_lowered_eval {n r m : Nat} (C : BatchOracleCircuit n r m)
    (O : List Bool → Prop) (x : Transcript n) :
    C.lowered.eval O x = C.eval O x := by
  have htrace (t : Nat) : C.lowered.trace O x t = C.trace O x t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      unfold BatchOracleCircuit.trace
      rw [ih]
      split
      · simp only [BatchOracleCircuit.lowered]
        congr 2
        funext j
        exact congrArg (BitOracleTime.characteristic O) (wordCircuit_lower_eval _ _)
      · rfl
  unfold BatchOracleCircuit.eval
  rw [htrace]
  exact lower_circuit_eval C.output _

theorem batchOracleCircuit_lowered_gates {n r m : Nat} (C : BatchOracleCircuit n r m) :
    C.lowered.totalGates = C.totalLoweredGates ∧ C.totalLoweredGates ≤ 3 * C.totalFormulaNodes := by
  refine ⟨rfl, ?_⟩
  unfold BatchOracleCircuit.totalLoweredGates BatchOracleCircuit.totalFormulaNodes
  rw [Nat.mul_add, Finset.mul_sum]
  refine Nat.add_le_add (Finset.sum_le_sum fun t _ => ?_) (lower_circuit_gate_count C.output)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => wordCircuit_lower_gateCount (C.query t j)

/-! ### Compiling any `SATQueryCertificate.Generator` into P-uniform circuits -/

attribute [local instance] Verifier.stackEnum Verifier.labelEnum Verifier.regEnum Verifier.symbolEnum
  Verifier.labelEq Verifier.regEq Verifier.symbolEq

private theorem input_cell_eval (V : Verifier) (fixed : List Bool) {n : Nat}
    (x : Transcript n) (i : Nat) (z : Option (V.tm.Γ V.tm.k₀)) :
    (V.inputCell fixed n i z).eval x =
      decide (((fixed ++ List.ofFn x).map V.input.symm)[i]? = z) := by
  rw [List.getElem?_map, Verifier.inputCell]
  split
  · rename_i hi
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    rfl
  · rename_i hi
    rw [List.getElem?_append_right (Nat.le_of_not_gt hi)]
    split
    · rename_i hj
      rw [List.getElem?_eq_getElem (by simpa using hj), List.getElem_ofFn,
        UnboundedFormula.eval_select, UnboundedFormula.eval_input]
      cases x ⟨i - fixed.length, hj⟩ <;> rfl
    · rename_i hj
      rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)]
      rfl

private theorem initial_rep (V : Verifier) (fixed : List Bool) {n : Nat}
    (x : Transcript n) (ticks : Nat) :
    (V.initial fixed n ticks).Represents x (BoundedTM2.encode _ (V.start fixed x)) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  intro k i z
  by_cases h : k = V.tm.k₀
  · subst k
    simpa [Verifier.initial, Verifier.start, initList, BoundedTM2.encode, encodeTape] using
      input_cell_eval V fixed x i.val z
  · simp [Verifier.initial, h, Verifier.start, initList, BoundedTM2.encode, encodeTape]

private noncomputable def verifierWordCircuit (V : Verifier) (fixed : List Bool) (n ticks : Nat) :
    WordCircuit n (V.capacity fixed n ticks) :=
  let base := V.circuit fixed n ticks
  { gateCount := base.gateCount
    gate := base.gate
    posWire := fun j =>
      (gateIndex (Fin.last ticks)
        (bitAddress (.inr (.inr ⟨V.tm.k₁, j, some (V.output.symm true)⟩)))).natAdd n
    negWire := fun j =>
      (gateIndex (Fin.last ticks)
        (bitAddress (.inr (.inr ⟨V.tm.k₁, j, some (V.output.symm false)⟩)))).natAdd n }

private theorem filterMap_dual_rail (y : List Bool) (w : Nat) (hy : y.length ≤ w) :
    ((List.finRange w).filterMap fun j =>
      if decide (y[j.val]? = some true) then some true
      else if decide (y[j.val]? = some false) then some false
      else none) = y := by
  induction w generalizing y with
  | zero =>
    cases y with
    | nil => rfl
    | cons _ _ => simp at hy
  | succ w ih =>
    rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
    cases y with
    | nil =>
      simp only [Fin.val_zero, List.getElem?_nil, reduceCtorEq, decide_false, Bool.false_eq_true,
        ite_false]
      simp
    | cons b y' =>
      simp only [List.length_cons] at hy
      have htail := ih y' (by omega)
      cases b with
      | true =>
        simp only [Fin.val_zero, List.getElem?_cons_zero, decide_true, ite_true]
        congr 1
      | false =>
        simp only [Fin.val_zero, List.getElem?_cons_zero, Option.some.injEq,
          Bool.false_eq_true, decide_false, ite_false, decide_true, ite_true]
        congr 1

theorem generator_realize_verifier (G : Generator) (fixed : List Bool) {n : Nat}
    (x : Transcript n) (ticks : Nat) (ht : G.clock.eval (fixed.length + n) ≤ ticks) :
    let F := timedGenerator G
    let V := FiniteControl.restrict F.tm F.inputAlphabet F.outputAlphabet
    ∃ c : V.tm.Cfg, Nonempty (EvalsToInTime V.tm.step (V.start fixed x) (some c) ticks) ∧
      c.l = none ∧ c.stk V.tm.k₁ = (G.generate (fixed ++ List.ofFn x)).map V.output.symm := by
  let F := timedGenerator G
  let V := FiniteControl.restrict F.tm F.inputAlphabet F.outputAlphabet
  let word := fixed ++ List.ofFn x
  have hlen : word.length = fixed.length + n := by simp [word]
  obtain ⟨r0⟩ : Nonempty (EvalsToInTime F.tm.step (initList F.tm (word.map F.inputAlphabet.symm))
      (some (haltList F.tm ((G.generate word).map F.outputAlphabet.symm))) ticks) := by
    have hr := F.outputsFun word
    have hle : F.time.eval (id word).length ≤ ticks := by
      change G.clock.eval word.length ≤ ticks
      rwa [hlen]
    exact ⟨⟨hr.toEvalsTo, hr.steps_le_m.trans hle⟩⟩
  obtain ⟨c, run, eq⟩ := FiniteControl.realize F.tm F.inputAlphabet F.outputAlphabet word _ r0
  refine ⟨c, run, congrArg (fun d : F.tm.Cfg => d.l) eq, ?_⟩
  have hout := congrArg (fun d : F.tm.Cfg => d.stk F.tm.k₁) eq
  change (FiniteControl.erase c).stk F.tm.k₁ = (haltList F.tm _).stk F.tm.k₁ at hout
  rw [BitMachineCompose.halt_at] at hout
  apply List.map_injective_iff.mpr (@Subtype.val_injective _ (fun z =>
    Sigma.mk F.tm.k₁ z ∈ FiniteControl.pool F.tm F.inputAlphabet F.outputAlphabet))
  erw [List.map_map]
  exact hout

private theorem verifier_wordCircuit_eval (G : Generator) (fixed : List Bool) {n : Nat}
    (x : Transcript n) (ticks : Nat) (ht : G.clock.eval (fixed.length + n) ≤ ticks) :
    let F := timedGenerator G
    let V := FiniteControl.restrict F.tm F.inputAlphabet F.outputAlphabet
    (verifierWordCircuit V fixed n ticks).eval x = G.generate (fixed ++ List.ofFn x) := by
  set F := timedGenerator G
  set V := FiniteControl.restrict F.tm F.inputAlphabet F.outputAlphabet
  obtain ⟨c, ⟨run⟩, halt, out⟩ := generator_realize_verifier G fixed x ticks ht
  change c.stk V.tm.k₁ = (G.generate (fixed ++ List.ofFn x)).map V.output.symm at out
  have hs (k : V.tm.K) : ((V.start fixed x).stk k).length ≤ fixed.length + n := by
    by_cases hk : k = V.tm.k₀
    · subst k; simp [Verifier.start, initList]
    · simp [Verifier.start, initList, hk]
  have hbit (j : Fin (V.capacity fixed n ticks)) (b : Bool) :
      (clockCircuit V.tm.m ticks (V.initial fixed n ticks)
        (.inr (.inr ⟨V.tm.k₁, j, some (V.output.symm b)⟩))).eval x =
        decide ((G.generate (fixed ++ List.ofFn x))[j.val]? = some b) := by
    have eq := clock_circuit_eval_timed V.tm (V.initial fixed n ticks) x (V.start fixed x) c
      (fixed.length + n) (Nat.succ_pos _) (Nat.le_succ _) hs (initial_rep V fixed x ticks)
      halt run (.inr (.inr ⟨V.tm.k₁, j, some (V.output.symm b)⟩))
    rw [eq]
    simp only [indexedBit, BoundedTM2.encode, encodeTape, out, List.getElem?_map]
    cases (G.generate (fixed ++ List.ofFn x))[j.val]? with
    | none => simp
    | some b' => simp [V.output.symm.injective.eq_iff]
  have hlen : (G.generate (fixed ++ List.ofFn x)).length ≤ V.capacity fixed n ticks := by
    have hstk := iterate_stutter_stack_size V.tm (V.start fixed x) (fixed.length + n) ticks hs V.tm.k₁
    rw [run_at_fixed_clock V.tm run halt] at hstk
    have hlo : (c.stk V.tm.k₁).length = (G.generate (fixed ++ List.ofFn x)).length := by
      rw [out, List.length_map]
    unfold Verifier.capacity
    omega
  have hp (j : Fin (V.capacity fixed n ticks)) :
      ((verifierWordCircuit V fixed n ticks).posCircuit j).eval x =
        decide ((G.generate (fixed ++ List.ofFn x))[j.val]? = some true) := hbit j true
  have hn (j : Fin (V.capacity fixed n ticks)) :
      ((verifierWordCircuit V fixed n ticks).negCircuit j).eval x =
        decide ((G.generate (fixed ++ List.ofFn x))[j.val]? = some false) := hbit j false
  change (verifierWordCircuit V fixed n ticks).eval x = _
  unfold WordCircuit.eval
  simp only [hp, hn]
  exact filterMap_dual_rail _ _ hlen

theorem verifier_encodeCircuit_writer (V : Verifier) {B : Type} {s fixed : B → List Bool}
    {n ticks : B → Nat} (hf : Writes s fixed) (hn : Counts s n) (ht : Counts s ticks) :
    Writes s (fun b => ActualRankEncoding.encodeCircuit (V.circuit (fixed b) (n b) (ticks b))) := by
  have hc : Counts s (fun b => V.capacity (fixed b) (n b) (ticks b)) :=
    ((hf.length.add hn).add (ht.mul (Counts.constant s (machinePushBound V.tm)))).add
      (Counts.constant s 1)
  have hwidth := V.slots_count hc
  have hg : Counts s (fun b => (V.circuit (fixed b) (n b) (ticks b)).gateCount) :=
    (ht.add (Counts.constant s 1)).mul hwidth
  obtain ⟨a₀, b₀, hout_eq⟩ := V.output_port
  have hout : Counts s (fun b => (V.circuit (fixed b) (n b) (ticks b)).output.val) :=
    (hn.add (((Counts.constant s a₀).add (hc.mul (Counts.constant s b₀))).add
      (((Counts.constant s V.cellBase).add (hc.mul (Counts.constant s V.cellFactor))).mul ht))).same
      fun b => (hout_eq (fixed b) (n b) (ticks b)).symm
  let m := fun b => (V.circuit (fixed b) (n b) (ticks b)).gateCount
  have hgates : Writes (rowInput s m)
      (fun z => encodeFormula ((V.circuit (fixed z.1) (n z.1) (ticks z.1)).gate z.2)) :=
    V.clock_formula (hn.row m) (hc.row m) (fun _ => Nat.succ_pos _)
      (fun z => V.initial (fixed z.1) (n z.1) (ticks z.1))
      (fun z => V.readout (fixed z.1) (n z.1) (ticks z.1))
      (fun z => ticks z.1)
      (V.initial_writer (hf.row m) (hn.row m) (fun z => ticks z.1))
      (fun z => z.2) (Counts.column s m)
  exact (hg.unary.append hout.unary).append
    (Writes.rows hg (fun b i => encodeFormula ((V.circuit (fixed b) (n b) (ticks b)).gate i)) hgates)

private theorem verifier_wordCircuit_writer (V : Verifier) {B : Type} {s fixed : B → List Bool}
    {n ticks : B → Nat} (hf : Writes s fixed) (hn : Counts s n) (ht : Counts s ticks) :
    Writes s (fun b => (verifierWordCircuit V (fixed b) (n b) (ticks b)).encode) := by
  let cap := fun b => V.capacity (fixed b) (n b) (ticks b)
  have hc : Counts s cap :=
    ((hf.length.add hn).add (ht.mul (Counts.constant s (machinePushBound V.tm)))).add
      (Counts.constant s 1)
  have hwidth := V.slots_count hc
  have hg : Counts s (fun b => (verifierWordCircuit V (fixed b) (n b) (ticks b)).gateCount) :=
    (ht.add (Counts.constant s 1)).mul hwidth
  have wireWriter (bit : Bool) :
      Writes (rowInput s cap) (fun z => unary (n z.1 +
        ((bitAddress (Γ := V.tm.Γ) (Λ := V.tm.Λ) (σ := V.tm.σ)
          (.inr (.inr ⟨V.tm.k₁, z.2, some (V.output.symm bit)⟩))).val +
          V.slots (cap z.1) * ticks z.1))) := by
    obtain ⟨a₀, b₀, c₀, haddr⟩ := V.cell_address V.tm.k₁ (some (V.output.symm bit))
    have ha : Counts (rowInput s cap) (fun z =>
        (bitAddress (Γ := V.tm.Γ) (Λ := V.tm.Λ) (σ := V.tm.σ)
          (.inr (.inr ⟨V.tm.k₁, z.2, some (V.output.symm bit)⟩))).val) :=
      (((Counts.constant _ a₀).add ((hc.row cap).mul (Counts.constant _ b₀))).add
        ((Counts.column s cap).mul (Counts.constant _ c₀))).same fun z => (haddr (cap z.1) z.2).symm
    exact ((hn.row cap).add (ha.add ((hwidth.row cap).mul (ht.row cap)))).unary
  have hpos := Writes.rows hc
    (fun b j => unary ((verifierWordCircuit V (fixed b) (n b) (ticks b)).posWire j).val)
    (wireWriter true)
  have hneg := Writes.rows hc
    (fun b j => unary ((verifierWordCircuit V (fixed b) (n b) (ticks b)).negWire j).val)
    (wireWriter false)
  let m := fun b => (V.circuit (fixed b) (n b) (ticks b)).gateCount
  have hgates := Writes.rows hg
    (fun b i => encodeFormula ((verifierWordCircuit V (fixed b) (n b) (ticks b)).gate i))
    (V.clock_formula (hn.row m) (hc.row m) (fun _ => Nat.succ_pos _)
      (fun z => V.initial (fixed z.1) (n z.1) (ticks z.1))
      (fun z => V.readout (fixed z.1) (n z.1) (ticks z.1))
      (fun z => ticks z.1)
      (V.initial_writer (hf.row m) (hn.row m) (fun z => ticks z.1))
      (fun z => z.2) (Counts.column s m))
  exact (((hg.unary.append hc.unary).append hpos).append hneg).append hgates

private noncomputable def verifierSizePoly (V : Verifier) (clock : Polynomial Nat) : Polynomial Nat :=
  let cap := X + clock * C (machinePushBound V.tm) + 1
  let gates := (clock + 1) * (C V.cellBase + cap * C V.cellFactor)
  C 3 * (gates * C V.gateMax) + gates + cap

private theorem verifier_size_bounds (V : Verifier) (clock : Polynomial Nat)
    (fixed : List Bool) (n : Nat) :
    let m := fixed.length + n
    let ticks := clock.eval m
    let cap := V.capacity fixed n ticks
    let C := V.circuit fixed n ticks
    let P := verifierSizePoly V clock
    cap ≤ P.eval m ∧ C.gateCount ≤ P.eval m ∧
    C.formulaNodes ≤ P.eval m ∧ 3 * C.formulaNodes ≤ P.eval m ∧
    (lowerCircuit C).gateCount ≤ P.eval m := by
  dsimp only
  set m := fixed.length + n
  set ticks := clock.eval m
  have hg := V.circuit_gates fixed n ticks
  have hn := V.circuit_nodes fixed n ticks
  rw [hg] at hn
  have hl := lower_circuit_gate_count (V.circuit fixed n ticks)
  have hP : (verifierSizePoly V clock).eval m =
      3 * ((ticks + 1) * (V.cellBase + V.capacity fixed n ticks * V.cellFactor) * V.gateMax) +
        (ticks + 1) * (V.cellBase + V.capacity fixed n ticks * V.cellFactor) +
        V.capacity fixed n ticks := by
    simp [verifierSizePoly, Verifier.capacity, m, ticks]
  omega

/-- Every polynomial-time bit generator compiles into a single polynomial-size,
P-uniform family of shared-body `WordCircuit`s (and bounded-fan-in `WordGateCircuit`s)
parameterized by an arbitrary fixed prefix `fixed` and raw input length `n`. -/
theorem generator_word_circuit_family (G : Generator) :
    ∃ (width : Nat → Nat) (C : (fixed : List Bool) → (n : Nat) → WordCircuit n (width (fixed.length + n)))
      (P : Polynomial Nat),
      (∀ fixed n,
        width (fixed.length + n) ≤ P.eval (fixed.length + n) ∧
        (C fixed n).gateCount ≤ P.eval (fixed.length + n) ∧
        (C fixed n).formulaNodes ≤ P.eval (fixed.length + n) ∧
        (C fixed n).lower.gateCount ≤ P.eval (fixed.length + n)) ∧
      (∀ fixed n (x : Transcript n),
        (C fixed n).eval x = G.generate (fixed ++ List.ofFn x) ∧
        (C fixed n).lower.eval x = G.generate (fixed ++ List.ofFn x)) ∧
      (∀ {B : Type} {s fixed : B → List Bool} {n : B → Nat},
        Writes s fixed → Counts s n →
        Writes s (fun b => (C (fixed b) (n b)).encode)) := by
  let F := timedGenerator G
  let V := FiniteControl.restrict F.tm F.inputAlphabet F.outputAlphabet
  let width : Nat → Nat := fun m => m + G.clock.eval m * machinePushBound V.tm + 1
  let C : (fixed : List Bool) → (n : Nat) → WordCircuit n (width (fixed.length + n)) :=
    fun fixed n => verifierWordCircuit V fixed n (G.clock.eval (fixed.length + n))
  refine ⟨width, C, verifierSizePoly V G.clock, fun fixed n => ?_, fun fixed n x => ?_, ?_⟩
  · obtain ⟨hcap, hg, hn, h3n, _⟩ := verifier_size_bounds V G.clock fixed n
    exact ⟨hcap, hg, hn, (wordCircuit_lower_gateCount (C fixed n)).trans h3n⟩
  · have he := verifier_wordCircuit_eval G fixed x (G.clock.eval (fixed.length + n)) le_rfl
    exact ⟨he, (wordCircuit_lower_eval _ x).trans he⟩
  · intro B s fixed n hf hn
    exact verifier_wordCircuit_writer V hf hn ((hf.length.add hn).eval G.clock)

/-- Every polynomial-time Boolean generator compiles into a single polynomial-size,
P-uniform family of `BooleanCircuit`s (and bounded-fan-in `GateCircuit`s) with
standard `ActualRankEncoding.encodeCircuit` descriptions. -/
theorem generator_bool_circuit_family (G : Generator) :
    ∃ (C : List Bool → (n : Nat) → BooleanCircuit n) (P : Polynomial Nat),
      (∀ fixed n,
        (C fixed n).gateCount ≤ P.eval (fixed.length + n) ∧
        (C fixed n).formulaNodes ≤ P.eval (fixed.length + n) ∧
        (lowerCircuit (C fixed n)).gateCount ≤ P.eval (fixed.length + n)) ∧
      (∀ fixed n (x : Transcript n) (b : Bool),
        G.generate (fixed ++ List.ofFn x) = [b] →
        (C fixed n).eval x = b ∧ (lowerCircuit (C fixed n)).toCircuit.eval x = b) ∧
      (∀ {B : Type} {s fixed : B → List Bool} {n : B → Nat},
        Writes s fixed → Counts s n →
        Writes s (fun b => ActualRankEncoding.encodeCircuit (C (fixed b) (n b)))) := by
  let F := timedGenerator G
  let V := FiniteControl.restrict F.tm F.inputAlphabet F.outputAlphabet
  let C : List Bool → (n : Nat) → BooleanCircuit n :=
    fun fixed n => V.circuit fixed n (G.clock.eval (fixed.length + n))
  refine ⟨C, verifierSizePoly V G.clock, fun fixed n => ?_, fun fixed n x b hb => ?_, ?_⟩
  · obtain ⟨_, hg, hn, _, hl⟩ := verifier_size_bounds V G.clock fixed n
    exact ⟨hg, hn, hl⟩
  · obtain ⟨c, run, halt, out⟩ := generator_realize_verifier G fixed x _ le_rfl
    rw [hb, List.map_singleton] at out
    have he := V.circuit_eval fixed x (G.clock.eval (fixed.length + n)) b ⟨c, run, halt, out⟩
    exact ⟨he, (lower_circuit_eval _ x).trans he⟩
  · intro B s fixed n hf hn
    exact verifier_encodeCircuit_writer V hf hn ((hf.length.add hn).eval G.clock)

/-! ### Helper for unframed length-indexed circuits from `Writes` and `Tests` -/

private theorem uniform_word_circuit_of_writes {A : Type} {enc out : A → List Bool}
    (hw : Writes enc out) :
    ∃ (width : Nat → Nat) (C : (n : Nat) → WordCircuit n (width n)) (P : Polynomial Nat),
      (∀ n, width n ≤ P.eval n ∧ (C n).gateCount ≤ P.eval n ∧
        (C n).formulaNodes ≤ P.eval n ∧ (C n).lower.gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => (C n).encode) ∧
      ∀ a (x : Transcript (enc a).length), List.ofFn x = enc a →
        (C (enc a).length).eval x = out a ∧ (C (enc a).length).lower.eval x = out a := by
  obtain ⟨G, hG⟩ := hw
  obtain ⟨width, C, P, hsize, heval, hunif⟩ := generator_word_circuit_family G
  refine ⟨fun n => width ([].length + n), C [], P, fun n => by simpa using hsize [] n,
    hunif (Writes.fixed _ []) (Writes.input _), fun a x hx => ?_⟩
  have he := heval [] (enc a).length x
  simpa [hx, hG a] using he

private theorem uniform_bool_circuit_of_tests {A : Type} {enc : A → List Bool} {out : A → Bool}
    (ht : Tests enc out) :
    ∃ (C : (n : Nat) → BooleanCircuit n) (P : Polynomial Nat),
      (∀ n, (C n).gateCount ≤ P.eval n ∧ (C n).formulaNodes ≤ P.eval n ∧
        (lowerCircuit (C n)).gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => ActualRankEncoding.encodeCircuit (C n)) ∧
      ∀ a (x : Transcript (enc a).length), List.ofFn x = enc a →
        (C (enc a).length).eval x = out a ∧ (lowerCircuit (C (enc a).length)).toCircuit.eval x = out a := by
  obtain ⟨G, hG⟩ := ht
  obtain ⟨C, P, hsize, heval, hunif⟩ := generator_bool_circuit_family G
  refine ⟨C [], P, fun n => by simpa using hsize [] n,
    hunif (Writes.fixed _ []) (Writes.input _), fun a x hx => ?_⟩
  exact heval [] (enc a).length x (out a) (by simpa [hx] using hG a)

/-! ### Explicit P-uniform circuit size bounds for Q1 components -/

theorem schedule_circuit_family :
    ∃ (width : Nat → Nat) (C : (n : Nat) → WordCircuit n (width n)) (P : Polynomial Nat),
      (∀ n, width n ≤ P.eval n ∧ (C n).gateCount ≤ P.eval n ∧
        (C n).formulaNodes ≤ P.eval n ∧ (C n).lower.gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => (C n).encode) ∧
      ∀ r m,
        (C (pairInput r m).length).eval (pairInput r m).get = encodeSchedule (schedule r m) ∧
        (C (pairInput r m).length).lower.eval (pairInput r m).get = encodeSchedule (schedule r m) := by
  obtain ⟨width, C, P, hs, hu, he⟩ := uniform_word_circuit_of_writes schedule_writer
  exact ⟨width, C, P, hs, hu, fun r m => he (r, m) (pairInput r m).get (List.ofFn_get _)⟩

theorem minBudget_circuit_family :
    ∃ (width : Nat → Nat) (C : (n : Nat) → WordCircuit n (width n)) (P : Polynomial Nat),
      (∀ n, width n ≤ P.eval n ∧ (C n).gateCount ≤ P.eval n ∧
        (C n).formulaNodes ≤ P.eval n ∧ (C n).lower.gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => (C n).encode) ∧
      ∀ a r,
        (C (pairInput a r).length).eval (pairInput a r).get = List.replicate (minBudget a r) true ∧
        (C (pairInput a r).length).lower.eval (pairInput a r).get = List.replicate (minBudget a r) true := by
  obtain ⟨width, C, P, hs, hu, he⟩ := uniform_word_circuit_of_writes minBudget_writer
  exact ⟨width, C, P, hs, hu, fun a r => he (a, r) (pairInput a r).get (List.ofFn_get _)⟩

theorem fitsBudget_circuit_family :
    ∃ (C : (n : Nat) → BooleanCircuit n) (P : Polynomial Nat),
      (∀ n, (C n).gateCount ≤ P.eval n ∧ (C n).formulaNodes ≤ P.eval n ∧
        (lowerCircuit (C n)).gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => ActualRankEncoding.encodeCircuit (C n)) ∧
      ∀ len r m,
        let w := unary len ++ unary r ++ unary m
        (C w.length).eval w.get = decide (len ≤ balancedCapacity r m) ∧
        (lowerCircuit (C w.length)).toCircuit.eval w.get = decide (len ≤ balancedCapacity r m) := by
  obtain ⟨C, P, hs, hu, he⟩ := uniform_bool_circuit_of_tests fitsBudget_writer
  refine ⟨C, P, hs, hu, fun len r m => ?_⟩
  simpa [fitsBudget_eq] using he (len, r, m) (unary len ++ unary r ++ unary m).get (List.ofFn_get _)

theorem cut_circuit_family :
    ∃ (width : Nat → Nat) (C : (n : Nat) → WordCircuit n (width n)) (P : Polynomial Nat),
      (∀ n, width n ≤ P.eval n ∧ (C n).gateCount ≤ P.eval n ∧
        (C n).formulaNodes ≤ P.eval n ∧ (C n).lower.gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => (C n).encode) ∧
      ∀ lo len k j,
        (C (cutInput lo len k j).length).eval (cutInput lo len k j).get =
          List.replicate (cut lo len k j) true ∧
        (C (cutInput lo len k j).length).lower.eval (cutInput lo len k j).get =
          List.replicate (cut lo len k j) true := by
  obtain ⟨width, C, P, hs, hu, he⟩ := uniform_word_circuit_of_writes cut_writer
  exact ⟨width, C, P, hs, hu, fun lo len k j =>
    he (lo, len, k, j) (cutInput lo len k j).get (List.ofFn_get _)⟩

theorem step_circuit_family :
    ∃ (width : Nat → Nat) (C : (n : Nat) → WordCircuit n (width n)) (P : Polynomial Nat),
      (∀ n, width n ≤ P.eval n ∧ (C n).gateCount ≤ P.eval n ∧
        (C n).formulaNodes ≤ P.eval n ∧ (C n).lower.gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => (C n).encode) ∧
      ∀ st answers,
        (C (stepInput st answers).length).eval (stepInput st answers).get =
          encodeState (st.step answers) ∧
        (C (stepInput st answers).length).lower.eval (stepInput st answers).get =
          encodeState (st.step answers) := by
  obtain ⟨width, C, P, hs, hu, he⟩ := uniform_word_circuit_of_writes step_writer
  exact ⟨width, C, P, hs, hu, fun st answers =>
    he (st, answers) (stepInput st answers).get (List.ofFn_get _)⟩

theorem round_batch_circuit_family :
    ∃ (width : Nat → Nat) (C : (n : Nat) → WordCircuit n (width n)) (P : Polynomial Nat),
      (∀ n, width n ≤ P.eval n ∧ (C n).gateCount ≤ P.eval n ∧
        (C n).formulaNodes ≤ P.eval n ∧ (C n).lower.gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => (C n).encode) ∧
      ∀ word a r m bits t,
        let inp := roundInput word a r m bits t
        (C inp.length).eval inp.get = (runFlat a r m bits t).encodeBatch word ∧
        (C inp.length).lower.eval inp.get = (runFlat a r m bits t).encodeBatch word := by
  obtain ⟨width, C, P, hs, hu, he⟩ := uniform_word_circuit_of_writes round_batch_writer
  exact ⟨width, C, P, hs, hu, fun word a r m bits t =>
    he (word, a, r, m, bits, t) (roundInput word a r m bits t).get (List.ofFn_get _)⟩

theorem slot_query_circuit_family :
    ∃ (width : Nat → Nat) (C : (n : Nat) → WordCircuit n (width n)) (P : Polynomial Nat),
      (∀ n, width n ≤ P.eval n ∧ (C n).gateCount ≤ P.eval n ∧
        (C n).formulaNodes ≤ P.eval n ∧ (C n).lower.gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => (C n).encode) ∧
      ∀ word a r m bits t j,
        let inp := slotInput word a r m bits t j
        (C inp.length).eval inp.get = thresholdQuery word ((runFlat a r m bits t).cut j) ∧
        (C inp.length).lower.eval inp.get = thresholdQuery word ((runFlat a r m bits t).cut j) := by
  obtain ⟨width, C, P, hs, hu, he⟩ := uniform_word_circuit_of_writes slot_query_writer
  exact ⟨width, C, P, hs, hu, fun word a r m bits t j =>
    he (word, a, r, m, bits, t, j) (slotInput word a r m bits t j).get (List.ofFn_get _)⟩

theorem state_query_circuit_family :
    ∃ (width : Nat → Nat) (C : (n : Nat) → WordCircuit n (width n)) (P : Polynomial Nat),
      (∀ n, width n ≤ P.eval n ∧ (C n).gateCount ≤ P.eval n ∧
        (C n).formulaNodes ≤ P.eval n ∧ (C n).lower.gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => (C n).encode) ∧
      ∀ st j word,
        let inp := encodeState st ++ (unary j ++ word)
        (C inp.length).eval inp.get = thresholdQuery word (st.cut j) ∧
        (C inp.length).lower.eval inp.get = thresholdQuery word (st.cut j) := by
  let S := fun p : State × Nat × List Bool => encodeState p.1 ++ (unary p.2.1 ++ p.2.2)
  obtain ⟨hst, rest⟩ := read_encodeState_prefix (Writes.input S)
  obtain ⟨hj, hw⟩ := Writes.splitUnary rest
  obtain ⟨width, C, P, hs, hu, he⟩ := uniform_word_circuit_of_writes (writes_state_query hst hw hj)
  exact ⟨width, C, P, hs, hu, fun st j word =>
    he (st, j, word) (encodeState st ++ (unary j ++ word)).get (List.ofFn_get _)⟩

theorem trace_parity_circuit_family {A : Type} {inp : A → List Bool} {D : A → Program}
    (M : Uniform inp D) :
    ∃ (C : (n : Nat) → BooleanCircuit n) (P : Polynomial Nat),
      (∀ n, (C n).gateCount ≤ P.eval n ∧ (C n).formulaNodes ≤ P.eval n ∧
        (lowerCircuit (C n)).gateCount ≤ P.eval n) ∧
      Writes (fun n : Nat => List.replicate n true) (fun n => ActualRankEncoding.encodeCircuit (C n)) ∧
      ∀ x a r m bits,
        let w := traceInput (inp x) a r m bits
        (C w.length).eval w.get = decideParity (D x).bottom (runFlat a r m bits r) ∧
        (lowerCircuit (C w.length)).toCircuit.eval w.get =
          decideParity (D x).bottom (runFlat a r m bits r) := by
  obtain ⟨C, P, hs, hu, he⟩ := uniform_bool_circuit_of_tests (trace_parity_writer M)
  exact ⟨C, P, hs, hu, fun x a r m bits =>
    he (x, a, r, m, bits) (traceInput (inp x) a r m bits).get (List.ofFn_get _)⟩

/-! ### Complete `r`-round `BatchOracleCircuit` family and Q1 size bounds -/

private theorem read_quadInput {B : Type} {s : B → List Bool} {n a r m : B → Nat}
    (h : Writes s (fun b => quadInput (n b) (a b) (r b) (m b))) :
    Counts s n ∧ Counts s a ∧ Counts s r ∧ Counts s m := by
  have h1 : Writes s (fun b => unary (n b) ++ (unary (a b) ++ (unary (r b) ++ unary (m b)))) :=
    h.eq fun _ => by simp [quadInput, List.append_assoc]
  obtain ⟨hn, r1⟩ := Writes.splitUnary h1
  obtain ⟨ha, r2⟩ := Writes.splitUnary r1
  obtain ⟨hr, r3⟩ := Writes.splitUnary r2
  have hm := (Writes.splitUnary (w := fun _ => []) (r3.eq fun _ => (List.append_nil _).symm)).1
  exact ⟨hn, ha, hr, hm⟩

private theorem fixedHeader_length (n a r m : Nat) :
    (fixedHeader n a r m).length = n + a + r + m + 4 := by
  simp only [fixedHeader, List.length_append, unary_length]
  omega

private theorem fixedSlotHeader_length (n a r m t j : Nat) :
    (fixedSlotHeader n a r m t j).length = n + a + r + m + t + j + 6 := by
  simp only [fixedSlotHeader, fixedRoundHeader, fixedHeader_length, List.length_append, unary_length]
  omega

private theorem totalBudget_le (r m : Nat) : totalBudget r m ≤ m := by
  unfold totalBudget; split <;> omega

private theorem ofFn_fin_append {m n : Nat} (a : Transcript m) (b : Transcript n) :
    List.ofFn (Fin.append a b) = List.ofFn a ++ List.ofFn b := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split
    · rename_i hm
      simpa using Fin.append_left a b ⟨i, hm⟩
    · rename_i hm
      have hn : i - m < n := by simp at h1; omega
      have heq : (⟨i, by simpa using h1⟩ : Fin (m + n)) = Fin.natAdd m ⟨i - m, hn⟩ := by
        ext; simp; omega
      rw [heq, Fin.append_right]

private theorem batch_trace_matches_oracle {n a r m : Nat} (C : BatchOracleCircuit n r m)
    (O : List Bool → Prop) (w : Transcript n)
    (hquery : ∀ (t : Fin r) (j : Fin (roundBudget r m t.val)) (past : Transcript (prefixBudget r m t.val)),
      (C.query t j).eval (Fin.append w past) =
        thresholdQuery (List.ofFn w) ((runFlat a r m (List.ofFn past) t.val).cut j.val))
    (t : Nat) (ht : t ≤ r) :
    C.trace O w t =
      (encodeTranscript (oracleTranscript a r m (RankCutPlan.reply O (List.ofFn w)))).take
        (prefixBudget r m t) := by
  set reply := RankCutPlan.reply O (List.ofFn w)
  induction t with
  | zero => simp [BatchOracleCircuit.trace, prefixBudget_zero]
  | succ t ih =>
    have htr : t < r := ht
    have hprev := ih (Nat.le_of_lt htr)
    unfold BatchOracleCircuit.trace
    rw [dite_eq_left htr, hprev]
    dsimp only
    have hpast : (fun i : Fin (prefixBudget r m t) =>
        ((encodeTranscript (oracleTranscript a r m reply)).take (prefixBudget r m t))[i.val]?.getD false) =
        oraclePast a r m reply t := by
      funext i
      rw [List.getElem?_take_of_lt i.isLt]
      rfl
    have hrep : (List.ofFn fun j : Fin (roundBudget r m t) =>
        BitOracleTime.characteristic O
          ((C.query ⟨t, htr⟩ j).eval (Fin.append w
            (fun i => ((encodeTranscript (oracleTranscript a r m reply)).take
              (prefixBudget r m t))[i.val]?.getD false)))) =
        List.ofFn (oracleTranscript a r m reply ⟨t, htr⟩) := by
      congr 1
      funext j
      rw [hpast, hquery ⟨t, htr⟩ j _, runFlat_past_eq a r m reply (Nat.le_of_lt htr)]
      rfl
    rw [hrep, prefixBudget_succ htr]
    have hslice := encodeTranscript_slice (oracleTranscript a r m reply) htr
    rw [← hslice, ← List.take_add]

private theorem reaches_iff_le_circuit {d : Program} {v c : Nat}
    (hr : IsRank d.graph d.output d.system v) : d.reaches c ↔ c ≤ v := by
  refine ⟨hr.2 c, fun hc => ?_⟩
  obtain ⟨_, _, levels⟩ := rank_levels hr
  have level := levels ⟨c, Nat.lt_succ_of_le hc⟩
  exact rank_monotone level.2.1 level.2.2.1

/-- Complete P-uniform balanced-batch oracle circuit family for any uniform
adaptive rank-truncation program family `D`. For every `(n, a, r, m)`:
- `C n a r m` runs `r` adaptive parallel rounds with `roundBudget r m t` queries
  in round `t` (total `totalBudget r m ≤ m`);
- each query circuit reads only the `n`-bit input and the `prefixBudget r m t`
  replies from strictly earlier rounds;
- total gates, formula nodes, and lowered bounded-fan-in (`≤ 2`) gates are all
  bounded by `P.eval (n + a + r + m)` for a single polynomial `P`;
- both the output circuit and every query circuit are P-uniformly generated;
- whenever `a + 1 ≤ balancedCapacity r m` and `rank (D x) ≤ a`, evaluating
  `C (inp x).length a r m` (or its lowered fan-in-`≤ 2` version) against the single
  fixed NP threshold oracle `O` returns `(D x).answer` and reproduces the exact
  balanced-search transcript. -/
theorem balanced_batch_oracle_circuits {A : Type} {inp : A → List Bool} {D : A → Program}
    (M : Uniform inp D) (valid : ∀ x, (D x).Valid) :
    ∃ (O : List Bool → Prop)
      (C : (n a r m : Nat) → BatchOracleCircuit n r m)
      (P : Polynomial Nat),
      InNP O ∧
      (∀ x c, O (thresholdQuery (inp x) c) ↔ (D x).reaches c) ∧
      (∀ n a r m,
        (C n a r m).totalGates ≤ P.eval (n + a + r + m) ∧
        (C n a r m).totalFormulaNodes ≤ P.eval (n + a + r + m) ∧
        (C n a r m).totalLoweredGates ≤ P.eval (n + a + r + m) ∧
        ∀ (t : Fin r) (j : Fin (roundBudget r m t.val)),
          (C n a r m).width t j ≤ P.eval (n + a + r + m)) ∧
      Writes (fun p : Nat × Nat × Nat × Nat => quadInput p.1 p.2.1 p.2.2.1 p.2.2.2)
        (fun p => ActualRankEncoding.encodeCircuit (C p.1 p.2.1 p.2.2.1 p.2.2.2).output) ∧
      Writes
        (fun z : Σ p : Nat × Nat × Nat × Nat, Σ t : Fin p.2.2.1, Fin (roundBudget p.2.2.1 p.2.2.2 t.val) =>
          slotKeyInput z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2.1.val z.2.2.val)
        (fun z => ((C z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2).query z.2.1 z.2.2).encode) ∧
      (∀ n a r m (w : Transcript n) (t : Fin r) (j : Fin (roundBudget r m t.val))
          (past : Transcript (prefixBudget r m t.val)),
        ((C n a r m).query t j).eval (Fin.append w past) =
          thresholdQuery (List.ofFn w) ((runFlat a r m (List.ofFn past) t.val).cut j.val)) ∧
      (∀ x a r m v,
        a + 1 ≤ balancedCapacity r m →
        IsRank (D x).graph (D x).output (D x).system v →
        v ≤ a →
        (C (inp x).length a r m).eval O (inp x).get = (D x).answer ∧
        (C (inp x).length a r m).lowered.eval O (inp x).get = (D x).answer ∧
        (C (inp x).length a r m).trace O (inp x).get r =
          encodeTranscript (oracleTranscript a r m (RankCutPlan.reply O (inp x)))) := by
  obtain ⟨O, hnp, hO⟩ := RankCutPlan.thresholds M valid
  obtain ⟨Gq, hGq⟩ := fixed_slot_query_writer
  obtain ⟨qWidth, qCirc, Pq, hqSize, hqEval, hqUnif⟩ := generator_word_circuit_family Gq
  obtain ⟨Go, hGo⟩ := fixed_trace_parity_writer M
  obtain ⟨oCirc, Po, hoSize, hoEval, hoUnif⟩ := generator_bool_circuit_family Go
  let C (n a r m : Nat) : BatchOracleCircuit n r m :=
    { width := fun t j =>
        qWidth ((fixedSlotHeader n a r m t.val j.val).length + (n + prefixBudget r m t.val))
      query := fun t j => qCirc (fixedSlotHeader n a r m t.val j.val) (n + prefixBudget r m t.val)
      output := oCirc (fixedHeader n a r m) (n + totalBudget r m) }
  let S : Polynomial Nat := Polynomial.C 2 * X + Polynomial.C 6
  let P : Polynomial Nat := X * Pq.comp S + Pq.comp S + Po.comp S
  have hS_slot (n a r m t j : Nat) (ht : t < r) (hj : j < roundBudget r m t) :
      (fixedSlotHeader n a r m t j).length + (n + prefixBudget r m t) ≤ S.eval (n + a + r + m) := by
    rw [fixedSlotHeader_length]
    have hp := prefixBudget_add_roundBudget_le (r := r) (m := m) (t := t) ht
    have htb := totalBudget_le r m
    simp only [S, eval_add, eval_mul, eval_C, eval_X]
    omega
  have hS_out (n a r m : Nat) :
      (fixedHeader n a r m).length + (n + totalBudget r m) ≤ S.eval (n + a + r + m) := by
    rw [fixedHeader_length]
    have htb := totalBudget_le r m
    simp only [S, eval_add, eval_mul, eval_C, eval_X]
    omega
  have hsum_count (r m k : Nat) :
      (∑ t : Fin r, ∑ _j : Fin (roundBudget r m t.val), k) ≤ m * k := by
    have h1 : (∑ t : Fin r, ∑ _j : Fin (roundBudget r m t.val), k) =
        (∑ t : Fin r, roundBudget r m t.val) * k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by simp
    rw [h1]
    apply Nat.mul_le_mul_right
    have h2 : (∑ t : Fin r, roundBudget r m t.val) = (schedule r m).sum := by
      rw [schedule, ← List.sum_ofFn]
      congr 1
      apply List.ext_getElem <;> simp
    rw [h2]
    exact schedule_sum_le r m
  have hquery (n a r m : Nat) (w : Transcript n) (t : Fin r) (j : Fin (roundBudget r m t.val))
      (past : Transcript (prefixBudget r m t.val)) :
      ((C n a r m).query t j).eval (Fin.append w past) =
        thresholdQuery (List.ofFn w) ((runFlat a r m (List.ofFn past) t.val).cut j.val) := by
    have he := (hqEval (fixedSlotHeader n a r m t.val j.val) (n + prefixBudget r m t.val)
      (Fin.append w past)).1
    have happ : fixedSlotHeader n a r m t.val j.val ++ List.ofFn (Fin.append w past) =
        fixedSlotInput a r m t.val j.val (List.ofFn w) (List.ofFn past) := by
      rw [ofFn_fin_append]
      simp [fixedSlotHeader, fixedRoundHeader, fixedSlotInput, fixedRoundInput, fixedTraceInput,
        List.append_assoc]
    change (qCirc _ _).eval _ = _
    rw [he, happ]
    exact hGq ((a, r, m, t.val, j.val), List.ofFn w, List.ofFn past)
  refine ⟨O, C, P, hnp, hO, fun n a r m => ?_, ?_, ?_, hquery, fun x a r m v hcap hrk hv => ?_⟩
  · have hm : m ≤ n + a + r + m := by omega
    have hqBound (t : Fin r) (j : Fin (roundBudget r m t.val)) :
        Pq.eval ((fixedSlotHeader n a r m t.val j.val).length + (n + prefixBudget r m t.val)) ≤
          (Pq.comp S).eval (n + a + r + m) := by
      rw [eval_comp]
      exact nat_polynomial_eval_monotone Pq (hS_slot n a r m t.val j.val t.isLt j.isLt)
    have hoBound :
        Po.eval ((fixedHeader n a r m).length + (n + totalBudget r m)) ≤
          (Po.comp S).eval (n + a + r + m) := by
      rw [eval_comp]
      exact nat_polynomial_eval_monotone Po (hS_out n a r m)
    have hPe : P.eval (n + a + r + m) =
        (n + a + r + m) * (Pq.comp S).eval (n + a + r + m) +
          (Pq.comp S).eval (n + a + r + m) + (Po.comp S).eval (n + a + r + m) := by
      simp [P]
    have hsumLe (f : (t : Fin r) → Fin (roundBudget r m t.val) → Nat)
        (hf : ∀ t j, f t j ≤ (Pq.comp S).eval (n + a + r + m)) :
        (∑ t : Fin r, ∑ j : Fin (roundBudget r m t.val), f t j) ≤
          (n + a + r + m) * (Pq.comp S).eval (n + a + r + m) :=
      (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun j _ => hf t j).trans
        ((hsum_count r m _).trans (Nat.mul_le_mul_right _ hm))
    have htg : (C n a r m).totalGates ≤ P.eval (n + a + r + m) := by
      have h1 := hsumLe (fun t j => ((C n a r m).query t j).gateCount)
        (fun t j => (hqSize _ _).2.1.trans (hqBound t j))
      have h2 := (hoSize (fixedHeader n a r m) (n + totalBudget r m)).1.trans hoBound
      have h3 : (C n a r m).output.gateCount ≤ (Po.comp S).eval (n + a + r + m) := h2
      unfold BatchOracleCircuit.totalGates; omega
    have htn : (C n a r m).totalFormulaNodes ≤ P.eval (n + a + r + m) := by
      have h1 := hsumLe (fun t j => ((C n a r m).query t j).formulaNodes)
        (fun t j => (hqSize _ _).2.2.1.trans (hqBound t j))
      have h2 := (hoSize (fixedHeader n a r m) (n + totalBudget r m)).2.1.trans hoBound
      have h3 : (C n a r m).output.formulaNodes ≤ (Po.comp S).eval (n + a + r + m) := h2
      unfold BatchOracleCircuit.totalFormulaNodes; omega
    have htl : (C n a r m).totalLoweredGates ≤ P.eval (n + a + r + m) := by
      have h1 := hsumLe (fun t j => ((C n a r m).query t j).lower.gateCount)
        (fun t j => (hqSize _ _).2.2.2.trans (hqBound t j))
      have h2 := (hoSize (fixedHeader n a r m) (n + totalBudget r m)).2.2.trans hoBound
      have h3 : (lowerCircuit (C n a r m).output).gateCount ≤ (Po.comp S).eval (n + a + r + m) := h2
      unfold BatchOracleCircuit.totalLoweredGates; omega
    exact ⟨htg, htn, htl, fun t j =>
      ((hqSize _ _).1.trans (hqBound t j)).trans (by omega)⟩
  · let src := fun p : Nat × Nat × Nat × Nat => quadInput p.1 p.2.1 p.2.2.1 p.2.2.2
    obtain ⟨hn, _, hr, hm⟩ := read_quadInput (Writes.input src)
    exact hoUnif (Writes.input src) (hn.add (counts_totalBudget hr hm))
  · let Dom := Σ p : Nat × Nat × Nat × Nat, Σ t : Fin p.2.2.1, Fin (roundBudget p.2.2.1 p.2.2.2 t.val)
    let src := fun z : Dom => slotKeyInput z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2.1.val z.2.2.val
    have h0 : Writes src (fun z => unary z.2.2.val ++
        (unary z.2.1.val ++ quadInput z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2)) :=
      (Writes.input src).eq fun _ => by simp [src, slotKeyInput, roundKeyInput]
    obtain ⟨_, r1⟩ := Writes.splitUnary h0
    obtain ⟨ht, rq⟩ := Writes.splitUnary r1
    obtain ⟨hn, _, hr, hm⟩ := read_quadInput rq
    have hpref : Writes src (fun z => fixedSlotHeader z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2.1.val z.2.2.val) :=
      Writes.input src
    exact hqUnif hpref (hn.add (counts_prefixBudget hr hm ht))
  · have htr := batch_trace_matches_oracle (C (inp x).length a r m) O (inp x).get
      (hquery (inp x).length a r m (inp x).get) r le_rfl
    rw [List.ofFn_get, prefixBudget_self, ← encodeTranscript_length
      (oracleTranscript a r m (RankCutPlan.reply O (inp x))), List.take_length] at htr
    have hreply (c : Nat) (_ : c ≤ a + 1) : RankCutPlan.reply O (inp x) c = decide (c ≤ v) := by
      unfold RankCutPlan.reply BitOracleTime.characteristic
      exact decide_eq_decide.mpr ((hO x c).trans (reaches_iff_le_circuit hrk))
    obtain ⟨hlo, _⟩ := run_exact (RankCutPlan.reply O (inp x)) hv hcap hreply
    have hans : (D x).answer = decideParity (D x).bottom
        (runFlat a r m (List.ofFn (oracleTranscriptFlat a r m (RankCutPlan.reply O (inp x)))) r) := by
      rw [runFlat_full_eq, decideParity, hlo]
      exact rank_output (valid x) hrk
    have hfull_fn : (fun i : Fin (totalBudget r m) =>
        ((C (inp x).length a r m).trace O (inp x).get r)[i.val]?.getD false) =
        oracleTranscriptFlat a r m (RankCutPlan.reply O (inp x)) := by
      funext i
      rw [htr]
      rfl
    have hgo_eq : Go.generate (fixedHeader (inp x).length a r m ++
        List.ofFn (Fin.append (inp x).get (oracleTranscriptFlat a r m (RankCutPlan.reply O (inp x))))) =
        [decideParity (D x).bottom
          (runFlat a r m (List.ofFn (oracleTranscriptFlat a r m (RankCutPlan.reply O (inp x)))) r)] := by
      rw [ofFn_fin_append, List.ofFn_get]
      simpa [fixedTraceInput, List.append_assoc] using
        hGo ((a, r, m), x, List.ofFn (oracleTranscriptFlat a r m (RankCutPlan.reply O (inp x))))
    have heval : (C (inp x).length a r m).eval O (inp x).get = (D x).answer := by
      unfold BatchOracleCircuit.eval
      dsimp only
      rw [hfull_fn, hans]
      exact (hoEval (fixedHeader (inp x).length a r m) ((inp x).length + totalBudget r m)
        _ _ hgo_eq).1
    exact ⟨heval, (batchOracleCircuit_lowered_eval _ _ _).trans heval, htr⟩

/-- When `a`, `r`, and `m` are all uniformly polynomial-time computable in unary
from the instance encoding `inp x`, the balanced-batch oracle circuits have size
polynomial in `(inp x).length` alone and are P-uniformly generated directly from
`inp x`. -/
theorem poly_rank_budget_circuits {A : Type} {inp : A → List Bool} {D : A → Program}
    {a r m : A → Nat}
    (M : Uniform inp D) (valid : ∀ x, (D x).Valid)
    (ha : Counts inp a) (hr : Counts inp r) (hm : Counts inp m)
    (hcap : ∀ x, a x + 1 ≤ balancedCapacity (r x) (m x)) :
    ∃ (O : List Bool → Prop)
      (C : (x : A) → BatchOracleCircuit (inp x).length (r x) (m x))
      (Q : Polynomial Nat),
      InNP O ∧
      (∀ x c, O (thresholdQuery (inp x) c) ↔ (D x).reaches c) ∧
      (∀ x,
        (C x).totalGates ≤ Q.eval (inp x).length ∧
        (C x).totalFormulaNodes ≤ Q.eval (inp x).length ∧
        (C x).totalLoweredGates ≤ Q.eval (inp x).length) ∧
      Writes inp (fun x => ActualRankEncoding.encodeCircuit (C x).output) ∧
      Writes
        (fun z : Σ x : A, Σ t : Fin (r x), Fin (roundBudget (r x) (m x) t.val) =>
          unary z.2.2.val ++ unary z.2.1.val ++ inp z.1)
        (fun z => ((C z.1).query z.2.1 z.2.2).encode) ∧
      ∀ x v, IsRank (D x).graph (D x).output (D x).system v → v ≤ a x →
        (C x).eval O (inp x).get = (D x).answer ∧
        (C x).lowered.eval O (inp x).get = (D x).answer := by
  obtain ⟨O, C0, P, hnp, hO, hsize, houtUnif, hqUnif, _, heval⟩ :=
    balanced_batch_oracle_circuits M valid
  obtain ⟨pa, hpa⟩ := ha.bound
  obtain ⟨pr, hpr⟩ := hr.bound
  obtain ⟨pm, hpm⟩ := hm.bound
  let Q := P.comp (X + pa + pr + pm)
  let C (x : A) := C0 (inp x).length (a x) (r x) (m x)
  have hquad : Writes inp (fun x => quadInput (inp x).length (a x) (r x) (m x)) :=
    (((Writes.input inp).length.unary.append ha.unary).append hr.unary).append hm.unary
  let Dom := Σ x : A, Σ t : Fin (r x), Fin (roundBudget (r x) (m x) t.val)
  let src := fun z : Dom => unary z.2.2.val ++ unary z.2.1.val ++ inp z.1
  have hslot : Writes src (fun z =>
      slotKeyInput (inp z.1).length (a z.1) (r z.1) (m z.1) z.2.1.val z.2.2.val) := by
    have h0 : Writes src (fun z => unary z.2.2.val ++ (unary z.2.1.val ++ inp z.1)) :=
      (Writes.input src).eq fun _ => List.append_assoc _ _ _
    obtain ⟨hj, r1⟩ := Writes.splitUnary h0
    obtain ⟨ht, hx⟩ := Writes.splitUnary r1
    exact (hj.unary.append (ht.unary.append (hquad.pull Sigma.fst hx))).eq fun _ => rfl
  refine ⟨O, C, Q, hnp, hO, fun x => ?_,
    houtUnif.pull (fun x => ((inp x).length, a x, r x, m x)) hquad,
    hqUnif.pull (fun z : Dom => ⟨((inp z.1).length, a z.1, r z.1, m z.1), z.2⟩) hslot,
    fun x v hrk hv => ⟨(heval x _ _ _ v (hcap x) hrk hv).1, (heval x _ _ _ v (hcap x) hrk hv).2.1⟩⟩
  have hle : (inp x).length + a x + r x + m x ≤ (X + pa + pr + pm).eval (inp x).length := by
    have h1 := hpa x; have h2 := hpr x; have h3 := hpm x
    simp only [eval_add, eval_X]
    omega
  have hP : P.eval ((inp x).length + a x + r x + m x) ≤ Q.eval (inp x).length := by
    rw [show Q.eval (inp x).length = P.eval ((X + pa + pr + pm).eval (inp x).length) from eval_comp]
    exact nat_polynomial_eval_monotone P hle
  obtain ⟨h1, h2, h3, _⟩ := hsize (inp x).length (a x) (r x) (m x)
  exact ⟨h1.trans hP, h2.trans hP, h3.trans hP⟩

/-- Specialization of `poly_rank_budget_circuits` to the exact minimum Q1 query
budget `m x = minBudget (a x) (r x)` under polynomial unary bounds `a` and `r`. -/
theorem poly_optimal_rank_budget_circuits {A : Type} {inp : A → List Bool} {D : A → Program}
    {a r : A → Nat}
    (M : Uniform inp D) (valid : ∀ x, (D x).Valid)
    (ha : Counts inp a) (hr : Counts inp r)
    (hpos : ∀ x, a x = 0 ∨ 0 < r x) :
    let m := fun x => minBudget (a x) (r x)
    (∀ x, m x ≤ a x ∧ a x + 1 ≤ balancedCapacity (r x) (m x) ∧
      ∀ k, k < m x → balancedCapacity (r x) k < a x + 1) ∧
    ∃ (O : List Bool → Prop)
      (C : (x : A) → BatchOracleCircuit (inp x).length (r x) (m x))
      (Q : Polynomial Nat),
      InNP O ∧
      (∀ x c, O (thresholdQuery (inp x) c) ↔ (D x).reaches c) ∧
      (∀ x,
        (C x).totalGates ≤ Q.eval (inp x).length ∧
        (C x).totalFormulaNodes ≤ Q.eval (inp x).length ∧
        (C x).totalLoweredGates ≤ Q.eval (inp x).length) ∧
      Writes inp (fun x => ActualRankEncoding.encodeCircuit (C x).output) ∧
      Writes
        (fun z : Σ x : A, Σ t : Fin (r x), Fin (roundBudget (r x) (m x) t.val) =>
          unary z.2.2.val ++ unary z.2.1.val ++ inp z.1)
        (fun z => ((C z.1).query z.2.1 z.2.2).encode) ∧
      ∀ x v, IsRank (D x).graph (D x).output (D x).system v → v ≤ a x →
        (C x).eval O (inp x).get = (D x).answer ∧
        (C x).lowered.eval O (inp x).get = (D x).answer :=
  ⟨fun x => ⟨minBudget_le _ _, (minBudget_spec (hpos x)).1, (minBudget_spec (hpos x)).2⟩,
    poly_rank_budget_circuits M valid ha hr (counts_minBudget ha hr)
      (fun x => (minBudget_spec (hpos x)).1)⟩

/-- Length-indexed P-uniform family: when the rank bound `a n = pa.eval n` and
round budget `r n = pr.eval n` are polynomials in input length `n`, a single
`BatchOracleCircuit n (pr.eval n) (minBudget (pa.eval n) (pr.eval n))` generated
from `1^n` decides every length-`n` instance with polynomial size `≤ Q.eval n`. -/
theorem length_indexed_optimal_circuits {A : Type} {inp : A → List Bool} {D : A → Program}
    (M : Uniform inp D) (valid : ∀ x, (D x).Valid)
    (pa pr : Polynomial Nat) (hpos : ∀ n, pa.eval n = 0 ∨ 0 < pr.eval n) :
    let m := fun n => minBudget (pa.eval n) (pr.eval n)
    ∃ (O : List Bool → Prop)
      (C : (n : Nat) → BatchOracleCircuit n (pr.eval n) (m n))
      (Q : Polynomial Nat),
      InNP O ∧
      (∀ x c, O (thresholdQuery (inp x) c) ↔ (D x).reaches c) ∧
      (∀ n,
        (C n).totalGates ≤ Q.eval n ∧
        (C n).totalFormulaNodes ≤ Q.eval n ∧
        (C n).totalLoweredGates ≤ Q.eval n) ∧
      Writes (fun n : Nat => List.replicate n true)
        (fun n => ActualRankEncoding.encodeCircuit (C n).output) ∧
      Writes
        (fun z : Σ n : Nat, Σ t : Fin (pr.eval n), Fin (roundBudget (pr.eval n) (m n) t.val) =>
          unary z.2.2.val ++ unary z.2.1.val ++ List.replicate z.1 true)
        (fun z => ((C z.1).query z.2.1 z.2.2).encode) ∧
      ∀ x v, IsRank (D x).graph (D x).output (D x).system v → v ≤ pa.eval (inp x).length →
        (C (inp x).length).eval O (inp x).get = (D x).answer ∧
        (C (inp x).length).lowered.eval O (inp x).get = (D x).answer := by
  obtain ⟨O, C0, P, hnp, hO, hsize, houtUnif, hqUnif, _, heval⟩ :=
    balanced_batch_oracle_circuits M valid
  let m := fun n => minBudget (pa.eval n) (pr.eval n)
  let C (n : Nat) := C0 n (pa.eval n) (pr.eval n) (m n)
  let Q := P.comp (X + pa + pr + pa)
  let ones : Nat → List Bool := fun n => List.replicate n true
  have hn : Counts ones id := Writes.input ones
  have ha : Counts ones (fun n => pa.eval n) := hn.eval pa
  have hr : Counts ones (fun n => pr.eval n) := hn.eval pr
  have hm : Counts ones m := counts_minBudget ha hr
  have hquad : Writes ones (fun n => quadInput n (pa.eval n) (pr.eval n) (m n)) :=
    ((hn.unary.append ha.unary).append hr.unary).append hm.unary
  let Dom := Σ n : Nat, Σ t : Fin (pr.eval n), Fin (roundBudget (pr.eval n) (m n) t.val)
  let src := fun z : Dom => unary z.2.2.val ++ unary z.2.1.val ++ ones z.1
  have hslot : Writes src (fun z =>
      slotKeyInput z.1 (pa.eval z.1) (pr.eval z.1) (m z.1) z.2.1.val z.2.2.val) := by
    have h0 : Writes src (fun z => unary z.2.2.val ++ (unary z.2.1.val ++ ones z.1)) :=
      (Writes.input src).eq fun _ => List.append_assoc _ _ _
    obtain ⟨hj, r1⟩ := Writes.splitUnary h0
    obtain ⟨ht, hx⟩ := Writes.splitUnary r1
    exact (hj.unary.append (ht.unary.append (hquad.pull Sigma.fst hx))).eq fun _ => rfl
  refine ⟨O, C, Q, hnp, hO, fun n => ?_,
    houtUnif.pull (fun n => (n, pa.eval n, pr.eval n, m n)) hquad,
    hqUnif.pull (fun z : Dom => ⟨(z.1, pa.eval z.1, pr.eval z.1, m z.1), z.2⟩) hslot,
    fun x v hrk hv => ?_⟩
  · have hle : n + pa.eval n + pr.eval n + m n ≤ (X + pa + pr + pa).eval n := by
      have hml := minBudget_le (pa.eval n) (pr.eval n)
      simp only [eval_add, eval_X, m]
      omega
    have hP : P.eval (n + pa.eval n + pr.eval n + m n) ≤ Q.eval n := by
      rw [show Q.eval n = P.eval ((X + pa + pr + pa).eval n) from eval_comp]
      exact nat_polynomial_eval_monotone P hle
    obtain ⟨h1, h2, h3, _⟩ := hsize n (pa.eval n) (pr.eval n) (m n)
    exact ⟨h1.trans hP, h2.trans hP, h3.trans hP⟩
  · have hcap := (minBudget_spec (hpos (inp x).length)).1
    exact ⟨(heval x _ _ _ v hcap hrk hv).1, (heval x _ _ _ v hcap hrk hv).2.1⟩

end NPOracle.RankPlanCircuit
