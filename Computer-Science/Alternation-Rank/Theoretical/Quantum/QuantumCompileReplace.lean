import Theoretical.Quantum.QuantumCompileReplaceModel
import Theoretical.Quantum.QuantumCompile
import Theoretical.Witness.QuantumOracleCircuit
import Theoretical.Witness.LayerTrial
import Theoretical.Witness.LayerQuery
import Theoretical.Witness.QuantumLayer
import Theoretical.Witness.HiddenWitnessOptimum
import Theoretical.Quantum.PosetWitnessMinimax
import Theoretical.Quantum.PosetQueryEquivalence
import Theoretical.Witness.OrderedLayer
import Theoretical.Witness.OracleDiagonal
import Theoretical.Quantum.OrderedGramOptimum
import Theoretical.Witness.UniformQuantumCircuit
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Primrec.Basic

open scoped BigOperators

namespace NPOracle.OracleDiagonal.QuantumReplace

open QuantumQuery QuantumQuery.GateCircuit QuantumQuery.GateCompile QuantumOracleCircuit
open UniformQuantumCircuit OrderedGramSDP OrderedWitness

section FoldingLemmas

private theorem foldReplacedStages_spec {H Addr : Type} {l : Library H} {w : Nat}
    (prep : List (Call l w)) (entries : List (List (Call l w) ⊕ GateStage l Addr w))
    (f : Addr → Bool) (x : State w) :
    let pair := foldReplacedStages prep entries
    runStages pair.2 f (eval pair.1 x) =
      entries.foldl (fun st e => Sum.elim (fun gs => eval gs st)
        (fun s => eval s.gates (s.applyOracle f st)) e) (eval prep x) ∧
    pair.1.length + (pair.2.map fun s => s.gates.length).sum =
      prep.length + (entries.map (Sum.elim List.length fun s => s.gates.length)).sum ∧
    pair.2.map (fun s => s.layout.width) =
      entries.filterMap (Sum.elim (fun _ => none) fun s => some s.layout.width) := by
  induction entries generalizing prep x with
  | nil => simp [foldReplacedStages, runStages]
  | cons e rest ih =>
    cases e with
    | inl gs =>
      obtain ⟨h1, h2, h3⟩ := ih (prep ++ gs) x
      simp only [foldReplacedStages, List.foldl_cons, eval_append, List.map_cons, List.sum_cons,
        List.length_append, List.filterMap_cons, Sum.elim_inl] at h1 h2 h3 ⊢
      exact ⟨h1, by omega, h3⟩
    | inr s =>
      obtain ⟨h1, h2, h3⟩ := ih [] (eval s.gates (s.applyOracle f (eval prep x)))
      simp only [foldReplacedStages, runStages, List.foldl_cons, eval_nil, List.map_cons,
        List.sum_cons, List.length_nil, Nat.zero_add, List.length_append, List.filterMap_cons,
        Sum.elim_inr] at h1 h2 h3 ⊢
      rw [← eval_append] at h1
      exact ⟨h1, by omega, congrArg (s.layout.width :: ·) h3⟩

private theorem zipIdx_length {α : Type} (start : Nat) (xs : List α) :
    (zipIdx start xs).length = xs.length := by
  induction xs generalizing start with
  | nil => rfl
  | cons _ _ ih => simp [zipIdx, ih]

private theorem zipIdx_map_snd {α : Type} (start : Nat) (xs : List α) :
    (zipIdx start xs).map Prod.snd = xs := by
  induction xs generalizing start with
  | nil => rfl
  | cons _ _ ih => simp [zipIdx, ih]

private theorem apply_empty_layout {wires : Nat} (l : Layout wires) (hw : l.width = 0)
    (f : Bits l.addressBits → Bool) (x : State wires) :
    basisRelabel l.basis.symm (basisPermutation (batchPermutation f) (basisRelabel l.basis x)) = x := by
  apply PiLp.ext; intro b
  have hp : batchFlip f (l.basis b) = l.basis b :=
    Prod.ext rfl (Prod.ext (funext fun i => (by have := i.isLt; omega : False).elim) rfl)
  change x (l.basis.symm (batchFlip f (l.basis b))) = x b
  rw [hp, Equiv.symm_apply_apply]

private theorem eval_full_arity_gate {H : Type} {l : Library H} {w : Nat} (g : H)
    (hg : l.arity g = w) (x : State w) :
    (Call.mk (library := l) g (Equiv.refl _) hg.le).eval x =
      WithLp.toLp 2 fun b =>
        l.action g (WithLp.toLp 2 fun u => x (fun i => u (Fin.cast hg.symm i)))
          (fun i => b (Fin.cast hg i)) := by
  cases hg
  apply PiLp.ext; intro b
  have h := Call.eval_coordinate (Call.mk (library := l) g (Equiv.refl _) le_rfl) x
    (wireLayout (le_rfl : l.arity g ≤ l.arity g) (Equiv.refl _) b).1
    (wireLayout (le_rfl : l.arity g ≤ l.arity g) (Equiv.refl _) b).2
  change (Call.mk (library := l) g (Equiv.refl _) le_rfl).eval x
    ((wireLayout (le_rfl : l.arity g ≤ l.arity g) (Equiv.refl _)).symm
      (wireLayout (le_rfl : l.arity g ≤ l.arity g) (Equiv.refl _) b)) = _ at h
  rw [Equiv.symm_apply_apply] at h
  have h1 : (wireLayout (le_rfl : l.arity g ≤ l.arity g) (Equiv.refl _) b).1 = b := rfl
  have h2 : slice (basisRelabel (wireLayout (le_rfl : l.arity g ≤ l.arity g) (Equiv.refl _)) x)
      (wireLayout (le_rfl : l.arity g ≤ l.arity g) (Equiv.refl _) b).2 = x := by
    apply PiLp.ext; intro u; change x _ = x u; apply congrArg x; funext i
    exact wireLayout_symm_of_lt (le_rfl : l.arity g ≤ l.arity g) (Equiv.refl _) u _ i
  dsimp only [Call.coordinates] at h
  rw [h1, h2] at h; exact h

private theorem eval_liftBase {G K : Type} {lib : Library G} {w : Nat}
    {fixedAction : K → State w →ₗᵢ[ℂ] State w}
    (gs : List (Call lib w)) (x : State w) :
    eval (gs.map fun c => (⟨.base c.gate, c.order, c.fits⟩ : Call (replaceLib lib w fixedAction) w)) x =
      eval gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem fullLayerOracle_eq_compile_monotone (q : Nat) (bg : Oracle) (word : Word)
    (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) (i : Fin ((2 ^ q - 1) + 1)) :
    fullLayerOracle q bg z word =
      ((LayerQuery.member word).compile q bg).monotoneAnswer (· ≤ ·) OrderedWitness.active i z := by
  classical
  rw [LayerQuery.compile_member_independent q bg word z i]
  have hmem : fullLayerOracle q bg z word =
      (LayerQuery.member word).answer (install q bg (witnessPayload q (fun _ => True) z)) := by
    rw [fullLayerOracle]
    cases hv : install q bg (witnessPayload q (fun _ => True) z) word <;>
      simp [LayerQuery.answer, LayerQuery.truth, hv]
  rw [hmem, ← LayerQuery.compile_answer q bg (.member word) (fun _ => True) z]
  change ((LayerQuery.member word).compile q bg).answer (fun _ => True) z = _
  rw [LayerQuery.compile.eq_1]
  split
  · apply decide_eq_decide.mpr
    simp [WitnessQuestion.truth, WitnessQuestion.monotoneTruth, Marked]
  · apply decide_eq_decide.mpr
    simp only [WitnessQuestion.truth, WitnessQuestion.monotoneTruth, SuccessorEnvelope, BranchQuery]
    constructor
    · rintro ⟨_, ⟨_, hb⟩, _⟩ _ _
      exact ⟨[], ⟨rfl, hb⟩, fun _ h => (List.not_mem_nil h).elim⟩
    · intro h
      obtain ⟨_, ⟨rfl, hb⟩, _⟩ := h 0 le_rfl
      exact ⟨[], ⟨rfl, hb⟩, fun _ hm => (List.not_mem_nil hm).elim⟩

private theorem filter_paid_card {G V : Type} {lib : Library G} {wires : Nat}
    (p : Program lib V wires) : (paidSchedule p).length = p.paidRounds := by
  unfold paidSchedule Program.paidRounds Program.stage
  rw [List.length_map]
  have hgen : ∀ (ss : List (Stage lib V wires)),
      (ss.filter fun s => !s.direct && decide (0 < s.layout.width)).length =
        ((Finset.range ss.length).filter fun t =>
          (ss[t]?.getD Stage.empty).direct = false ∧ 0 < (ss[t]?.getD Stage.empty).layout.width).card := by
    intro ss; induction ss using List.reverseRecOn with
    | nil => simp
    | append_singleton ss s ih =>
      rw [List.filter_append, List.length_append, ih, List.length_append, List.length_singleton,
        Finset.range_add_one, Finset.filter_insert]
      have hcongr : (Finset.range ss.length).filter (fun t =>
          ((ss ++ [s])[t]?.getD Stage.empty).direct = false ∧ 0 < ((ss ++ [s])[t]?.getD Stage.empty).layout.width) =
          (Finset.range ss.length).filter (fun t =>
            (ss[t]?.getD Stage.empty).direct = false ∧ 0 < (ss[t]?.getD Stage.empty).layout.width) := by
        apply Finset.filter_congr; intro t ht
        rw [List.getElem?_append_left (Finset.mem_range.mp ht)]
      rw [hcongr]
      have hlast : (ss ++ [s])[ss.length]? = some s := by simp
      simp only [hlast, Option.getD_some, List.filter_cons, List.filter_nil]
      have hnm : ss.length ∉ (Finset.range ss.length).filter (fun t =>
          (ss[t]?.getD Stage.empty).direct = false ∧ 0 < (ss[t]?.getD Stage.empty).layout.width) := fun h =>
        (Nat.lt_irrefl _) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
      by_cases hcond : s.direct = false ∧ 0 < s.layout.width
      · have hb : (!s.direct && decide (0 < s.layout.width)) = true := by simp [hcond]
        simp [hcond, Finset.card_insert_of_notMem hnm]
      · have hb : (!s.direct && decide (0 < s.layout.width)) = false := by
          cases hd : s.direct <;> by_cases hw : 0 < s.layout.width <;> simp_all
        simp [hb, hcond]
  exact hgen p.stages

end FoldingLemmas

section M4Theorems

/-- Canonical `WitnessSchedule` extracted from `p : QuantumOracleCircuit.Program lib V wires`
on layer `q` over background oracle `bg`. -/
noncomputable def programWitnessSchedule {G V C : Type} {lib : Library G} {wires : Nat}
    (verifiers : VerifierLibrary V C) (p : Program lib V wires) (q : Nat) (bg : Oracle) :
    WitnessSchedule (Bits wires) (2 ^ q - 1) (2 ^ (4 * q)) where
  initial := p.start
  initial_unit := p.start_unit
  batch t :=
    let s := p.stage t
    { Address := Bits s.layout.addressBits
      Workspace := Bits (wires - (s.layout.width * s.layout.addressBits + s.layout.width))
      width := s.layout.width
      layout := s.layout.basis
      question := fun bits => (s.question verifiers bits).compile q bg
      budget := s.budget verifiers
      bounded := fun bits => ((s.question verifiers bits).compile_cost q bg).trans (s.question_budget verifiers bits).le }
  post t := eval (p.stage t).gates
  post_isometry t := eval_isometry (p.stage t).gates
  post_zero t := eval_zero (p.stage t).gates

/-- Exact monotone-envelope threshold cut for a compiled verifier stage. -/
noncomputable def monotoneStageCut {G V C : Type} {lib : Library G} {wires : Nat}
    (verifiers : VerifierLibrary V C) (q : Nat) (bg : Oracle)
    (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q)))
    (s : Stage lib V wires) (bits : Bits s.layout.addressBits) : Fin ((2 ^ q - 1) + 2) := by
  classical
  have hc : ∃ cut ≤ (2 ^ q - 1) + 1, ∀ i : Fin ((2 ^ q - 1) + 1),
      ((s.question verifiers bits).compile q bg).monotoneAnswer (· ≤ ·) OrderedWitness.active i z =
        decide (cut ≤ i.val) :=
    monotone_chain_cut _ fun _ _ hij hyes =>
      WitnessQuestion.monotone_answer_of_le (le := (· ≤ ·)) (fun h1 h2 => h1.trans h2)
        OrderedWitness.active hij z _ hyes
  exact ⟨hc.choose, Nat.lt_succ_of_le hc.choose_spec.1⟩

private theorem monotoneStageCut_spec {G V C : Type} {lib : Library G} {wires : Nat}
    (verifiers : VerifierLibrary V C) (q : Nat) (bg : Oracle)
    (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q)))
    (s : Stage lib V wires) (bits : Bits s.layout.addressBits) (i : Fin ((2 ^ q - 1) + 1)) :
    thresholdAnswer i (monotoneStageCut verifiers q bg z s bits) =
      ((s.question verifiers bits).compile q bg).monotoneAnswer (· ≤ ·) OrderedWitness.active i z := by
  classical
  unfold monotoneStageCut
  have hc := (Classical.choose_spec (monotone_chain_cut
    (fun j : Fin ((2 ^ q - 1) + 1) => ((s.question verifiers bits).compile q bg).monotoneAnswer
      (· ≤ ·) OrderedWitness.active j z)
    (fun _ _ hij hyes => WitnessQuestion.monotone_answer_of_le (le := (· ≤ ·))
      (fun h1 h2 => h1.trans h2) OrderedWitness.active hij z _ hyes))).2 i
  exact hc.symm

/-- M4 (gate-level replacement with `ReplaceGate`): for every `QuantumOracleCircuit.Program`,
`replaceProgram` yields a `GateQueryProgram` over `programReplaceLib` matching
`WitnessSchedule.simulate` and `orderedPlan` exactly, with `0` direct stages,
`rounds = p.paidRounds`, `schedule = paidSchedule p`, `totalWires = wires`, and
`gateCount = p.gateCount + directStageCount p`. -/
theorem replaceProgram_spec {G V C : Type} {lib : Library G} {wires : Nat}
    (verifiers : VerifierLibrary V C) (p : Program lib V wires) (q : Nat) (bg : Oracle)
    (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) :
    let rp := replaceProgram p q bg z (fun _ => monotoneStageCut verifiers q bg z)
    let sched := programWitnessSchedule verifiers p q bg
    rp.totalWires = wires ∧
    rp.rounds = p.paidRounds ∧
    rp.schedule = paidSchedule p ∧
    rp.gateCount = p.gateCount + directStageCount p ∧
    ∀ i : Fin ((2 ^ q - 1) + 1),
      rp.state (thresholdAnswer i) =
        runPrefix (sched.simulate (· ≤ ·) OrderedWitness.active i) (fun _ => sched.initial)
          p.stages.length z := by
  let cutFn : (t : Nat) → (s : Stage lib V wires) → Bits s.layout.addressBits → Fin ((2 ^ q - 1) + 2) :=
    fun _ => monotoneStageCut verifiers q bg z
  let lib' := programReplaceLib lib p q bg z
  let liftG (c : Call lib wires) : Call lib' wires := ⟨.base c.gate, c.order, c.fits⟩
  let entries := (zipIdx 0 p.stages).map fun (t, s) =>
    if s.direct then
      (Sum.inl (⟨.fixed t, Equiv.refl _, le_rfl⟩ :: s.gates.map liftG) :
        List (Call lib' wires) ⊕ GateStage lib' (Fin ((2 ^ q - 1) + 2)) wires)
    else if 0 < s.layout.width then
      .inr ⟨s.layout, cutFn t s, s.gates.map liftG⟩
    else
      .inl (s.gates.map liftG)
  have hsched : entries.filterMap (Sum.elim (fun _ => none) fun s => some s.layout.width) =
      paidSchedule p := by
    have hgen : ∀ (start : Nat) (ss : List (Stage lib V wires)),
        ((zipIdx start ss).map fun (t, s) =>
          if s.direct then (Sum.inl (⟨.fixed t, Equiv.refl _, le_rfl⟩ :: s.gates.map liftG) :
            List (Call lib' wires) ⊕ GateStage lib' (Fin ((2 ^ q - 1) + 2)) wires)
          else if 0 < s.layout.width then .inr ⟨s.layout, cutFn t s, s.gates.map liftG⟩
          else .inl (s.gates.map liftG)).filterMap
          (Sum.elim (fun _ => none) fun s => some s.layout.width) =
        (ss.filter fun s => !s.direct && decide (0 < s.layout.width)).map fun s => s.layout.width := by
      intro start ss; induction ss generalizing start with
      | nil => rfl
      | cons s rest ih =>
        simp only [zipIdx, List.map_cons, List.filterMap_cons, List.filter_cons]
        cases hd : s.direct <;> by_cases hw : 0 < s.layout.width <;> simp [hw, ih]
    exact hgen 0 p.stages
  have hgc : (entries.map (Sum.elim List.length fun s => s.gates.length)).sum =
      (p.stages.map fun s => s.gates.length).sum + directStageCount p := by
    have hgen : ∀ (start : Nat) (ss : List (Stage lib V wires)),
        (((zipIdx start ss).map fun (t, s) =>
          if s.direct then (Sum.inl (⟨.fixed t, Equiv.refl _, le_rfl⟩ :: s.gates.map liftG) :
            List (Call lib' wires) ⊕ GateStage lib' (Fin ((2 ^ q - 1) + 2)) wires)
          else if 0 < s.layout.width then .inr ⟨s.layout, cutFn t s, s.gates.map liftG⟩
          else .inl (s.gates.map liftG)).map
          (Sum.elim List.length fun s => s.gates.length)).sum =
        (ss.map fun s => s.gates.length).sum + (ss.filter fun s => s.direct).length := by
      intro start ss; induction ss generalizing start with
      | nil => rfl
      | cons s rest ih =>
        simp only [zipIdx, List.map_cons, List.sum_cons, List.filter_cons]
        cases hd : s.direct
        · by_cases hw : 0 < s.layout.width
          · simp only [Bool.false_eq_true, ite_false, hw, ite_true, Sum.elim_inr, List.length_map, ih]; omega
          · simp only [Bool.false_eq_true, ite_false, hw, Sum.elim_inl, List.length_map, ih]; omega
        · simp only [ite_true, Sum.elim_inl, List.length_cons, List.length_map, ih]; omega
    exact hgen 0 p.stages
  obtain ⟨_, hlen0, hsc0⟩ := foldReplacedStages_spec (p.prepare.map liftG) entries (thresholdAnswer 0)
    (EuclideanSpace.single p.input 1)
  have hsc_eq : (replaceProgram p q bg z cutFn).schedule = paidSchedule p := by
    change (foldReplacedStages (p.prepare.map liftG) entries).2.map (fun s => s.layout.width) = paidSchedule p
    rw [hsc0, hsched]
  refine ⟨rfl, ?_, hsc_eq, ?_, fun i => ?_⟩
  · have h1 : (replaceProgram p q bg z cutFn).rounds = (replaceProgram p q bg z cutFn).schedule.length := by
      simp [GateQueryProgram.rounds, GateQueryProgram.schedule]
    rw [h1, hsc_eq, filter_paid_card]
  · change (foldReplacedStages (p.prepare.map liftG) entries).1.length +
        ((foldReplacedStages (p.prepare.map liftG) entries).2.map fun s => s.gates.length).sum =
      p.prepare.length + (p.stages.map fun s => s.gates.length).sum + directStageCount p
    rw [hlen0, hgc, List.length_map]; omega
  obtain ⟨hrun, _, _⟩ := foldReplacedStages_spec (p.prepare.map liftG) entries (thresholdAnswer i)
    (EuclideanSpace.single p.input 1)
  change runStages (foldReplacedStages (p.prepare.map liftG) entries).2 (thresholdAnswer i)
    (eval (foldReplacedStages (p.prepare.map liftG) entries).1 (EuclideanSpace.single p.input 1)) = _
  rw [hrun, show eval (p.prepare.map liftG) (EuclideanSpace.single p.input 1) = p.start from
    eval_liftBase (lib := lib) p.prepare (EuclideanSpace.single p.input 1)]
  let sched := programWitnessSchedule verifiers p q bg
  have hprefix : ∀ (k : Nat), k ≤ p.stages.length →
      (entries.take k).foldl (fun st e => Sum.elim (fun gs => eval gs st)
        (fun s => eval s.gates (s.applyOracle (thresholdAnswer i) st)) e) p.start =
      runPrefix (sched.simulate (· ≤ ·) OrderedWitness.active i) (fun _ => p.start) k z := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have hlt : k < p.stages.length := hk
      have hlen_e : k < entries.length := by simp [entries, zipIdx_length, hlt]
      rw [List.take_succ_eq_append_getElem hlen_e, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih hlt.le]
      have hzip_get : ∀ (start : Nat) (ss : List (Stage lib V wires)) (j : Nat) (hj : j < ss.length),
          (zipIdx start ss)[j]'(by rw [zipIdx_length]; exact hj) = (start + j, ss[j]'hj) := by
        intro start ss; induction ss generalizing start with
        | nil => intro _ hj; simp at hj
        | cons s rest ihs =>
          intro j hj; cases j with
          | zero => simp [zipIdx]
          | succ j =>
            simp only [zipIdx, List.getElem_cons_succ, ihs (start + 1) j (by simpa using hj)]
            congr 1; omega
      have hget : entries[k]'hlen_e =
          let s := p.stages[k]'hlt
          if s.direct then (Sum.inl (⟨.fixed k, Equiv.refl _, le_rfl⟩ :: s.gates.map liftG) :
            List (Call lib' wires) ⊕ GateStage lib' (Fin ((2 ^ q - 1) + 2)) wires)
          else if 0 < s.layout.width then .inr ⟨s.layout, cutFn k s, s.gates.map liftG⟩
          else .inl (s.gates.map liftG) := by
        dsimp only [entries]; rw [List.getElem_map, hzip_get 0 p.stages k hlt, Nat.zero_add]
      rw [hget]
      set s := p.stages[k]'hlt
      set x := runPrefix (sched.simulate (· ≤ ·) OrderedWitness.active i) (fun _ => p.start) k z
      have hps : p.stage k = s := by simp [Program.stage, List.getElem?_eq_getElem hlt, s]
      have hsim_eq : runPrefix (sched.simulate (· ≤ ·) OrderedWitness.active i) (fun _ => p.start) (k + 1) z =
          eval s.gates (basisRelabel s.layout.basis.symm
            (basisPermutation (batchPermutation fun bits =>
              ((s.question verifiers bits).compile q bg).monotoneAnswer (· ≤ ·) OrderedWitness.active i z)
              (basisRelabel s.layout.basis x))) := by
        change eval (p.stage k).gates (basisRelabel (p.stage k).layout.basis.symm
          (basisPermutation (batchPermutation fun bits =>
            (((p.stage k).question verifiers bits).compile q bg).monotoneAnswer (· ≤ ·) OrderedWitness.active i z)
            (basisRelabel (p.stage k).layout.basis x))) = _
        generalize p.stage k = s' at hps ⊢; subst hps; rfl
      rw [hsim_eq]
      have hlift_s : eval (s.gates.map liftG) = eval s.gates := funext fun y => eval_liftBase (lib := lib) s.gates y
      cases hd : s.direct
      · by_cases hw : 0 < s.layout.width
        · simp only [hd, Bool.false_eq_true, ite_false, hw, ite_true, Sum.elim_inr, GateStage.applyOracle, hlift_s]
          have hfn : thresholdAnswer i ∘ cutFn k s =
              fun bits => ((s.question verifiers bits).compile q bg).monotoneAnswer (· ≤ ·) OrderedWitness.active i z :=
            funext fun bits => monotoneStageCut_spec verifiers q bg z s bits i
          rw [hfn]
        · simp only [hd, Bool.false_eq_true, ite_false, hw, Sum.elim_inl, hlift_s]
          rw [apply_empty_layout s.layout (by omega)]
      · simp only [hd, ite_true, Sum.elim_inl, eval_cons, hlift_s]
        have hkind : s.kind = .direct := by
          cases hk : s.kind with | direct => rfl | verifier _ => simp [Stage.direct, hk] at hd
        have hfix : (Call.mk (library := lib') (.fixed k) (Equiv.refl _) le_rfl).eval x =
            basisRelabel s.layout.basis.symm
              (basisPermutation (batchPermutation fun bits =>
                ((s.question verifiers bits).compile q bg).monotoneAnswer (· ≤ ·) OrderedWitness.active i z)
                (basisRelabel s.layout.basis x)) := by
          refine (eval_full_arity_gate (l := lib') (.fixed k) rfl x).trans ?_
          simp only [lib', programReplaceLib, replaceLib, List.getElem?_eq_getElem hlt]
          have hfn : (fun bits => fullLayerOracle q bg z (decodeAddress bits)) =
              fun bits => ((s.question verifiers bits).compile q bg).monotoneAnswer (· ≤ ·) OrderedWitness.active i z := by
            funext bits; simp only [Stage.question, hkind]
            exact fullLayerOracle_eq_compile_monotone q bg (decodeAddress bits) z i
          rw [hfn]; rfl
        rw [show (Call.mk (library := lib') (.fixed k) (Equiv.refl _) (Nat.le_refl wires)).eval x = _ from hfix]
  have htake : entries.take p.stages.length = entries :=
    List.take_of_length_le (by simp [entries, zipIdx_length])
  rw [← htake]; exact hprefix p.stages.length le_rfl

/-- M4 (elementary-gate compilation of `O_*^z`): `replaceProgramElementary` compiles every direct
stage into reversible `{X, CNOT, CCNOT}` gates inside `sumLib lib elementaryLib`, using
`maxDirectAddressBits p` shared ancilla wires and preserving exact `WitnessSchedule.simulate`
semantics on the first `wires` wires (with ancillas cleanly restored to `|0⟩`). -/
theorem replaceProgramElementary_spec {G V C : Type} {lib : Library G} {wires : Nat}
    (verifiers : VerifierLibrary V C) (p : Program lib V wires) (q : Nat) (bg : Oracle)
    (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) :
    let rp := replaceProgramElementary p q bg z (fun _ => monotoneStageCut verifiers q bg z)
    let sched := programWitnessSchedule verifiers p q bg
    rp.totalWires = wires + maxDirectAddressBits p ∧
    rp.rounds = p.paidRounds ∧
    rp.schedule = paidSchedule p ∧
    rp.gateCount ≤ p.gateCount +
      ((p.stages.filter fun s => s.direct).map fun s =>
        s.layout.width * (2 ^ s.layout.addressBits * (4 * s.layout.addressBits + 1))).sum ∧
    ∀ i : Fin ((2 ^ q - 1) + 1),
      rp.state (thresholdAnswer i) =
        padState (Nat.le_add_right wires (maxDirectAddressBits p))
          (runPrefix (sched.simulate (· ≤ ·) OrderedWitness.active i) (fun _ => sched.initial)
            p.stages.length z) := by
  let cutFn : (t : Nat) → (s : Stage lib V wires) → Bits s.layout.addressBits → Fin ((2 ^ q - 1) + 2) :=
    fun _ => monotoneStageCut verifiers q bg z
  let ancCount := maxDirectAddressBits p
  let wires' := wires + ancCount
  have hw : wires ≤ wires' := Nat.le_add_right _ _
  let lib' := sumLib lib elementaryLib
  let liftG (c : Call lib wires) : Call lib' wires' := liftLeftCall (embedCall hw c)
  let anc : List (Fin wires') := List.ofFn fun i : Fin ancCount => ⟨wires + i.val, by have := i.isLt; omega⟩
  have hand : anc.Nodup := by
    simp only [anc, List.nodup_ofFn]; intro i j h; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
  have hanc_ge : ∀ a ∈ anc, wires ≤ a.val := by
    intro a ha; simp only [anc, List.mem_ofFn] at ha; rcases ha with ⟨i, rfl⟩; dsimp; omega
  have hanc_le : ∀ s ∈ p.stages, s.direct = true → s.layout.addressBits ≤ anc.length + 2 := by
    intro s hs hd
    have hmem : s.layout.addressBits ∈ (p.stages.filter fun s => s.direct).map (fun s => s.layout.addressBits) :=
      List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, hd⟩, rfl⟩
    have hle : s.layout.addressBits ≤ ancCount := by
      unfold ancCount maxDirectAddressBits
      generalize (p.stages.filter fun s => s.direct).map (fun s => s.layout.addressBits) = xs at hmem ⊢
      induction xs with
      | nil => cases hmem
      | cons x rest ih => rcases List.mem_cons.mp hmem with rfl | h' <;>
          [exact le_max_left _ _; exact (ih h').trans (le_max_right _ _)]
    simp only [anc, List.length_ofFn]; omega
  let entries := (zipIdx 0 p.stages).map fun (t, s) =>
    if s.direct then
      (Sum.inl ((batchOracleGates hw s.layout anc
          (fun bits => fullLayerOracle q bg z (decodeAddress bits))).map liftRightCall ++ s.gates.map liftG) :
        List (Call lib' wires') ⊕ GateStage lib' (Fin ((2 ^ q - 1) + 2)) wires')
    else if 0 < s.layout.width then
      .inr ⟨embedLayout hw s.layout, cutFn t s, s.gates.map liftG⟩
    else
      .inl (s.gates.map liftG)
  have hsched : entries.filterMap (Sum.elim (fun _ => none) fun s => some s.layout.width) =
      paidSchedule p := by
    have hgen : ∀ (start : Nat) (ss : List (Stage lib V wires)),
        ((zipIdx start ss).map fun (t, s) =>
          if s.direct then (Sum.inl ((batchOracleGates hw s.layout anc
              (fun bits => fullLayerOracle q bg z (decodeAddress bits))).map liftRightCall ++ s.gates.map liftG) :
            List (Call lib' wires') ⊕ GateStage lib' (Fin ((2 ^ q - 1) + 2)) wires')
          else if 0 < s.layout.width then .inr ⟨embedLayout hw s.layout, cutFn t s, s.gates.map liftG⟩
          else .inl (s.gates.map liftG)).filterMap
          (Sum.elim (fun _ => none) fun s => some s.layout.width) =
        (ss.filter fun s => !s.direct && decide (0 < s.layout.width)).map fun s => s.layout.width := by
      intro start ss; induction ss generalizing start with
      | nil => rfl
      | cons s rest ih =>
        dsimp only [zipIdx]
        rw [List.map_cons, List.filterMap_cons, List.filter_cons]
        have ihr := ih (start + 1)
        dsimp only at ihr ⊢
        cases hd : s.direct
        · by_cases hwt : 0 < s.layout.width
          · simp only [Bool.not_false, Bool.true_and, hwt, decide_true, Bool.false_eq_true,
              ite_false, ite_true, Sum.elim_inr, List.map_cons, ihr]; rfl
          · simp only [Bool.not_false, Bool.true_and, hwt, decide_false, Bool.false_eq_true,
              ite_false, Sum.elim_inl, ihr]
        · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_true, ite_false,
            Sum.elim_inl, ihr]
    exact hgen 0 p.stages
  have hgc : (entries.map (Sum.elim List.length fun s => s.gates.length)).sum ≤
      (p.stages.map fun s => s.gates.length).sum +
        ((p.stages.filter fun s => s.direct).map fun s =>
          s.layout.width * (2 ^ s.layout.addressBits * (4 * s.layout.addressBits + 1))).sum := by
    have hgen : ∀ (start : Nat) (ss : List (Stage lib V wires)), (∀ s ∈ ss, s ∈ p.stages) →
        (((zipIdx start ss).map fun (t, s) =>
          if s.direct then (Sum.inl ((batchOracleGates hw s.layout anc
              (fun bits => fullLayerOracle q bg z (decodeAddress bits))).map liftRightCall ++ s.gates.map liftG) :
            List (Call lib' wires') ⊕ GateStage lib' (Fin ((2 ^ q - 1) + 2)) wires')
          else if 0 < s.layout.width then .inr ⟨embedLayout hw s.layout, cutFn t s, s.gates.map liftG⟩
          else .inl (s.gates.map liftG)).map
          (Sum.elim List.length fun s => s.gates.length)).sum ≤
        (ss.map fun s => s.gates.length).sum +
          ((ss.filter fun s => s.direct).map fun s =>
            s.layout.width * (2 ^ s.layout.addressBits * (4 * s.layout.addressBits + 1))).sum := by
      intro start ss hsub; induction ss generalizing start with
      | nil => simp [zipIdx]
      | cons s rest ih =>
        have ihr := ih (start + 1) (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        dsimp only [zipIdx]
        rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.filter_cons]
        dsimp only at ihr ⊢
        cases hd : s.direct
        · simp only [Bool.false_eq_true, ite_false]
          by_cases hwt : 0 < s.layout.width
          · simp only [hwt, ite_true, Sum.elim_inr, List.length_map]; omega
          · simp only [hwt, ite_false, Sum.elim_inl, List.length_map]; omega
        · simp only [ite_true, List.map_cons, List.sum_cons, Sum.elim_inl, List.length_append, List.length_map]
          have hb := batchOracleGates_length hw s.layout anc
            (fun bits => fullLayerOracle q bg z (decodeAddress bits)) hand hanc_ge
            (hanc_le s (hsub s List.mem_cons_self) hd)
          omega
    exact hgen 0 p.stages (fun _ h => h)
  have hmap_liftG : ∀ (gs : List (Call lib wires)) (x : State wires),
      eval (gs.map liftG) (padState hw x) = padState hw (eval gs x) := by
    intro gs x
    rw [show gs.map liftG = (embedGates hw gs).map liftLeftCall by simp [liftG, embedGates, List.map_map],
      eval_liftLeft, eval_embed_padState]
  obtain ⟨_, hlen0, hsc0⟩ := foldReplacedStages_spec (p.prepare.map liftG) entries (thresholdAnswer 0)
    (EuclideanSpace.single (padBits p.input) 1)
  have hsc_eq : (replaceProgramElementary p q bg z cutFn).schedule = paidSchedule p := by
    change (foldReplacedStages (p.prepare.map liftG) entries).2.map (fun s => s.layout.width) = paidSchedule p
    rw [hsc0, hsched]
  refine ⟨rfl, ?_, hsc_eq, ?_, fun i => ?_⟩
  · have h1 : (replaceProgramElementary p q bg z cutFn).rounds = (replaceProgramElementary p q bg z cutFn).schedule.length := by
      simp [GateQueryProgram.rounds, GateQueryProgram.schedule]
    rw [h1, hsc_eq, filter_paid_card]
  · change (foldReplacedStages (p.prepare.map liftG) entries).1.length +
        ((foldReplacedStages (p.prepare.map liftG) entries).2.map fun s => s.gates.length).sum ≤
      p.prepare.length + (p.stages.map fun s => s.gates.length).sum + _
    rw [hlen0, List.length_map]; omega
  obtain ⟨hrun, _, _⟩ := foldReplacedStages_spec (p.prepare.map liftG) entries (thresholdAnswer i)
    (EuclideanSpace.single (padBits p.input) 1)
  change runStages (foldReplacedStages (p.prepare.map liftG) entries).2 (thresholdAnswer i)
    (eval (foldReplacedStages (p.prepare.map liftG) entries).1 (EuclideanSpace.single (padBits p.input) 1)) = _
  rw [hrun, ← padState_single hw p.input, hmap_liftG]
  let sched := programWitnessSchedule verifiers p q bg
  have hprefix : ∀ (k : Nat), k ≤ p.stages.length →
      (entries.take k).foldl (fun st e => Sum.elim (fun gs => eval gs st)
        (fun s => eval s.gates (s.applyOracle (thresholdAnswer i) st)) e) (padState hw p.start) =
      padState hw (runPrefix (sched.simulate (· ≤ ·) OrderedWitness.active i) (fun _ => p.start) k z) := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have hlt : k < p.stages.length := hk
      have hlen_e : k < entries.length := by simp [entries, zipIdx_length, hlt]
      rw [List.take_succ_eq_append_getElem hlen_e, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih hlt.le]
      have hzip_get : ∀ (start : Nat) (ss : List (Stage lib V wires)) (j : Nat) (hj : j < ss.length),
          (zipIdx start ss)[j]'(by rw [zipIdx_length]; exact hj) = (start + j, ss[j]'hj) := by
        intro start ss; induction ss generalizing start with
        | nil => intro _ hj; simp at hj
        | cons s rest ihs =>
          intro j hj; cases j with
          | zero => simp [zipIdx]
          | succ j => simp only [zipIdx, List.getElem_cons_succ, ihs (start + 1) j (by simpa using hj)]; congr 1; omega
      have hget : entries[k]'hlen_e =
          let s := p.stages[k]'hlt
          if s.direct then (Sum.inl ((batchOracleGates hw s.layout anc
              (fun bits => fullLayerOracle q bg z (decodeAddress bits))).map liftRightCall ++ s.gates.map liftG) :
            List (Call lib' wires') ⊕ GateStage lib' (Fin ((2 ^ q - 1) + 2)) wires')
          else if 0 < s.layout.width then .inr ⟨embedLayout hw s.layout, cutFn k s, s.gates.map liftG⟩
          else .inl (s.gates.map liftG) := by
        dsimp only [entries]; rw [List.getElem_map, hzip_get 0 p.stages k hlt, Nat.zero_add]
      rw [hget]
      set s := p.stages[k]'hlt
      set x := runPrefix (sched.simulate (· ≤ ·) OrderedWitness.active i) (fun _ => p.start) k z
      have hps : p.stage k = s := by simp [Program.stage, List.getElem?_eq_getElem hlt, s]
      have hsim_eq : runPrefix (sched.simulate (· ≤ ·) OrderedWitness.active i) (fun _ => p.start) (k + 1) z =
          eval s.gates (basisRelabel s.layout.basis.symm
            (basisPermutation (batchPermutation fun bits =>
              ((s.question verifiers bits).compile q bg).monotoneAnswer (· ≤ ·) OrderedWitness.active i z)
              (basisRelabel s.layout.basis x))) := by
        change eval (p.stage k).gates (basisRelabel (p.stage k).layout.basis.symm
          (basisPermutation (batchPermutation fun bits =>
            (((p.stage k).question verifiers bits).compile q bg).monotoneAnswer (· ≤ ·) OrderedWitness.active i z)
            (basisRelabel (p.stage k).layout.basis x))) = _
        generalize p.stage k = s' at hps ⊢; subst hps; rfl
      rw [hsim_eq]
      cases hd : s.direct
      · by_cases hwt : 0 < s.layout.width
        · simp only [hd, Bool.false_eq_true, ite_false, hwt, ite_true, GateStage.applyOracle, Sum.elim_inr]
          have hfn : thresholdAnswer i ∘ cutFn k s =
              fun bits => ((s.question verifiers bits).compile q bg).monotoneAnswer (· ≤ ·) OrderedWitness.active i z :=
            funext fun bits => monotoneStageCut_spec verifiers q bg z s bits i
          have he := embedLayout_applyOracle hw s.layout (thresholdAnswer i ∘ cutFn k s) x
          rw [show eval (s.gates.map liftG) (basisRelabel (embedLayout hw s.layout).basis.symm
              (basisPermutation (batchPermutation (thresholdAnswer i ∘ cutFn k s))
                (basisRelabel (embedLayout hw s.layout).basis (padState hw x)))) =
              eval (s.gates.map liftG) (padState hw (basisRelabel s.layout.basis.symm
                (basisPermutation (batchPermutation (thresholdAnswer i ∘ cutFn k s))
                  (basisRelabel s.layout.basis x)))) from congrArg _ he, hmap_liftG, hfn]
        · simp only [hd, Bool.false_eq_true, ite_false, hwt, hmap_liftG, Sum.elim_inl]
          rw [apply_empty_layout s.layout (by omega)]
      · simp only [hd, ite_true, eval_append, eval_liftRight, Sum.elim_inl]
        have hkind : s.kind = .direct := by
          cases hk : s.kind with | direct => rfl | verifier _ => simp [Stage.direct, hk] at hd
        have hb := batchOracleGates_spec hw s.layout anc
          (fun bits => fullLayerOracle q bg z (decodeAddress bits)) hand hanc_ge
          (hanc_le s (List.getElem_mem hlt) hd) x
        rw [show eval (s.gates.map liftG) _ = eval (s.gates.map liftG) (padState hw (basisRelabel s.layout.basis.symm
            (basisPermutation (batchPermutation fun bits => fullLayerOracle q bg z (decodeAddress bits))
              (basisRelabel s.layout.basis x)))) from congrArg _ hb, hmap_liftG]
        have hfn : (fun bits => fullLayerOracle q bg z (decodeAddress bits)) =
            fun bits => ((s.question verifiers bits).compile q bg).monotoneAnswer (· ≤ ·) OrderedWitness.active i z := by
          funext bits; simp only [Stage.question, hkind]
          exact fullLayerOracle_eq_compile_monotone q bg (decodeAddress bits) z i
        rw [hfn]
  have htake : entries.take p.stages.length = entries :=
    List.take_of_length_le (by simp [entries, zipIdx_length])
  rw [← htake]; exact hprefix p.stages.length le_rfl

/-- M3 + M4 minimax transfer directly for `QuantumOracleCircuit.Program`: if the witness-averaged
(or worst-case) success probability on layer `q` is at least `rate` for every rank `i`, then
`LinearBitAchieves (2 ^ q - 1) (widthFromList (paidSchedule p)) p.paidRounds (rate - loss)`. -/
theorem program_m4_minimax_transfer {G V C : Type} {lib : Library G} {wires : Nat}
    (verifiers : VerifierLibrary V C) (p : Program lib V wires) (q : Nat) (bg : Oracle)
    (rate : ℝ)
    (hs : ∀ i : Fin ((2 ^ q - 1) + 1), rate ≤
      ∑ z : Witnesses (2 ^ q - 1) (2 ^ (4 * q)), uniformPrior _ z *
        p.score verifiers q (install q bg (witnessPayload q (OrderedWitness.active i) z))) :
    LinearBitAchieves (2 ^ q - 1) (fun t => if (p.stage t).direct then 0 else (p.stage t).layout.width)
      p.stages.length
      (rate - ∑ t ∈ Finset.range p.stages.length,
        2 * Real.sqrt ((p.stage t).layout.width * ((p.stage t).budget verifiers : ℝ) / (2 ^ (4 * q) : Nat))) := by
  let sched := programWitnessSchedule verifiers p q bg
  let direct (t : Nat) := (p.stage t).direct
  have hdir : sched.DirectStages direct := by
    intro t ht z i bits
    have hkind : (p.stage t).kind = .direct := by
      cases hk : (p.stage t).kind with
      | direct => rfl
      | verifier _ => simp [direct, Stage.direct, hk] at ht
    simp only [sched, programWitnessSchedule, Stage.question, hkind]
    exact LayerQuery.compile_member_independent q bg (decodeAddress bits) z i
  have hscore_eq (i : Fin ((2 ^ q - 1) + 1)) (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) :
      p.score verifiers q (install q bg (witnessPayload q (OrderedWitness.active i) z)) =
        sched.orderedSuccess p.stages.length p.read i z := by
    have hst : ∀ k, p.state verifiers k (install q bg (witnessPayload q (OrderedWitness.active i) z)) =
        runPrefix (sched.original (OrderedWitness.active i)) (fun _ => sched.initial) k z := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        simp only [Program.state, runPrefix, Stage.applyOracle, WitnessSchedule.original,
          WitnessBatch.applyAnswers, sched, programWitnessSchedule] at ih ⊢
        rw [ih]
        have ha : (fun bits => ((p.stage k).question verifiers bits).answer
              (install q bg (witnessPayload q (OrderedWitness.active i) z))) =
            fun bits => (((p.stage k).question verifiers bits).compile q bg).answer
              (OrderedWitness.active i) z :=
          funext fun bits => (((p.stage k).question verifiers bits).compile_answer q bg _ z).symm
        rw [ha]
    simp only [Program.score, orderedLayerLabel_installed, hst, WitnessSchedule.orderedSuccess]
  refine sched.ordered_minimax_transfer direct hdir p.read p.stages.length (Nat.two_pow_pos _) rate
    (fun t => evalLinearIsometry (p.stage t).gates) (fun _ _ => rfl) (fun i => ?_)
  simpa only [hscore_eq] using hs i

/-- M4 minimax transfer for an arbitrary `GateQueryProgram lib (WitnessQuestion labels marks) wires`
over any finite poset `S` with bottom. -/
theorem gate_witness_m4_poset_transfer {G S : Type} [PartialOrder S] [OrderBot S] [Fintype S]
    {lib : Library G} {labels marks wires : Nat}
    (g : S → Bool) (active : S → Fin labels → Prop)
    (hm : ∀ ⦃F H⦄, F ≤ H → ∀ i, active F i → active H i)
    (p : GateQueryProgram lib (WitnessQuestion labels marks) wires)
    (direct : Nat → Bool) (budget : Nat → Nat)
    (hbdd : ∀ t < p.stages.length, ∀ s, p.stages[t]? = some s → ∀ u, (s.decode u).cost ≤ budget t)
    (hdir : ∀ t < p.stages.length, direct t = true → ∀ s, p.stages[t]? = some s →
      ∀ u, ∃ addr, s.decode u = .member addr)
    (hmarks : 0 < marks) (rate : ℝ)
    (hs : ∀ F : S, rate ≤
      ∑ z : Witnesses labels marks, uniformPrior _ z *
        p.successProb (fun q => q.answer (active F) z) (g F)) :
    LinearBitAchieves (posetAlternationDegree g)
      (fun t => if direct t then 0 else p.widthAt t) p.rounds
      (rate - ∑ t ∈ Finset.range p.rounds,
        2 * Real.sqrt ((p.widthAt t : ℝ) * (budget t : ℝ) / marks)) := by
  let emptyWB : WitnessBatch (Bits wires) labels marks :=
    { Address := PEmpty
      Workspace := Bits wires
      width := 0
      layout := ⟨fun b => (Fin.elim0, Fin.elim0, b), fun z => z.2.2, fun _ => rfl,
        fun _ => Prod.ext (funext fun i => i.elim0) (Prod.ext (funext fun i => i.elim0) rfl)⟩
      question := PEmpty.elim
      budget := 0
      bounded := fun a => a.elim }
  let sched : WitnessSchedule (Bits wires) labels marks :=
    { initial := p.start
      initial_unit := p.start_unit
      batch t := match h : p.stages[t]? with
        | none => emptyWB
        | some s =>
          have ht : t < p.stages.length := (List.getElem?_eq_some_iff.mp h).1
          ⟨Bits s.layout.addressBits, Bits s.workspaceWires, s.layout.width, s.layout.basis,
            s.decode, budget t, hbdd t ht s h⟩
      post t := match p.stages[t]? with | none => id | some s => eval s.gates
      post_isometry t := by cases p.stages[t]? with | none => exact isometry_id | some s => exact eval_isometry s.gates
      post_zero t := by cases p.stages[t]? with | none => rfl | some s => exact eval_zero s.gates }
  have hbatch_some (t : Nat) (s : GateStage lib (WitnessQuestion labels marks) wires)
      (hget : p.stages[t]? = some s) :
      sched.batch t = ⟨Bits s.layout.addressBits, Bits s.workspaceWires, s.layout.width, s.layout.basis,
        s.decode, budget t, hbdd t (List.getElem?_eq_some_iff.mp hget).1 s hget⟩ := by
    dsimp only [sched]; split
    · rename_i h'; rw [h'] at hget; cases hget
    · rename_i s' h'; rw [h'] at hget; cases hget; rfl
  have horig_step (act : Fin labels → Prop) (z : Witnesses labels marks) (k : Nat)
      (hlt : k < p.stages.length) (x : State wires) :
      sched.original act k z x =
        eval (p.stages[k]'hlt).gates ((p.stages[k]'hlt).applyOracle (fun q => q.answer act z) x) := by
    have hget : p.stages[k]? = some (p.stages[k]'hlt) := List.getElem?_eq_getElem hlt
    dsimp only [WitnessSchedule.original, sched]
    split
    · rename_i h'; rw [h'] at hget; cases hget
    · rename_i s' h'; rw [h'] at hget; cases hget; simp only [h']; rfl
  have hst : ∀ (act : Fin labels → Prop) (z : Witnesses labels marks) (k : Nat), k ≤ p.stages.length →
      runPrefix (sched.original act) (fun _ => sched.initial) k z =
        runStages (p.stages.take k) (fun q => q.answer act z) p.start := by
    intro act z k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have hlt : k < p.stages.length := hk
      rw [List.take_succ_eq_append_getElem hlt, runPrefix, ih hlt.le, horig_step act z k hlt]
      simp only [runStages, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hdir_sched (t : Nat) (ht : t < p.stages.length) (hd : direct t = true) :
      ∀ u : (sched.batch t).Address, ∃ addr, (sched.batch t).question u = .member addr := by
    have hget : p.stages[t]? = some (p.stages[t]'ht) := List.getElem?_eq_getElem ht
    dsimp only [sched]; split
    · rename_i h'; rw [h'] at hget; cases hget
    · rename_i s' h'; exact hdir t ht hd s' h'
  have hlin := sched.poset_minimax_transfer g active hm direct p.read p.stages.length hmarks rate
    hdir_sched
    (fun t => match p.stages[t]? with | none => LinearIsometry.id | some s => evalLinearIsometry s.gates)
    (fun t x => by cases h : p.stages[t]? <;> simp [sched, h, evalLinearIsometry])
    (fun F => by
      refine (hs F).trans_eq (Finset.sum_congr rfl fun z _ => ?_)
      rw [hst _ z p.stages.length le_rfl, List.take_of_length_le le_rfl]; rfl)
  have hw_eq : ∀ t < p.stages.length, sched.paidWidth direct t = (if direct t then 0 else p.widthAt t) := by
    intro t ht; have hget := List.getElem?_eq_getElem ht
    simp [WitnessSchedule.paidWidth, hbatch_some t _ hget, GateQueryProgram.widthAt, hget]
  have hloss_eq : sched.replacementLoss p.stages.length =
      ∑ t ∈ Finset.range p.stages.length,
        2 * Real.sqrt ((p.widthAt t : ℝ) * (budget t : ℝ) / marks) := by
    apply Finset.sum_congr rfl; intro t ht
    have hget := List.getElem?_eq_getElem (Finset.mem_range.mp ht)
    simp [hbatch_some t _ hget, GateQueryProgram.widthAt, hget]
  rw [hloss_eq] at hlin
  exact gram_sdp_iff_linear_bit.mp ((gram_sdp_schedule_congr hw_eq).mp (gram_sdp_iff_linear_bit.mpr hlin))

/-- M4 uniform syntax translator `replaceCircuitCode` is computable and parses cleanly
over `replaceLib` (for any fixed-gate interpretation of the direct stages) with `paidRounds`
and `gateCount = p.gateCount + directStageCount p` preserved. -/
theorem readCircuit_replaceCircuitCode {G V : Type} [Encodable G] [Encodable V]
    {lib : Library G} {wires : Nat} {raw : CircuitCode} {p : Program lib V wires}
    (hp : readCircuit lib raw = some ⟨wires, p⟩)
    (fixedAction : Nat → State wires →ₗᵢ[ℂ] State wires) :
    ∃ rp : Program (replaceLib lib wires fixedAction) V wires,
      readCircuit (replaceLib lib wires fixedAction) (replaceCircuitCode raw) = some ⟨wires, rp⟩ ∧
      rp.paidRounds = p.paidRounds ∧
      rp.stages.length = p.paidRounds ∧
      rp.gateCount = p.gateCount + directStageCount p := by
  let lib' := replaceLib lib wires fixedAction
  let liftG (c : Call lib wires) : Call lib' wires := ⟨.base c.gate, c.order, c.fits⟩
  have hdec_base : ∀ (k : Nat) (g : G), Encodable.decode k = some g →
      (Encodable.decode (2 * k) : Option (ReplaceGate G Nat)) = some (.base g) := by
    intro k g hg
    have h2 : Nat.bodd (2 * k) = false ∧ Nat.div2 (2 * k) = k :=
      ⟨by simp, by rw [Nat.div2_val]; omega⟩
    have hsum : (Encodable.decode (α := G ⊕ Nat) (2 * k)) = some (.inl g) := by
      rw [Encodable.decode_sum_val, Encodable.decodeSum, h2.1, h2.2]
      simp [hg]
    show (Encodable.decode (α := G ⊕ Nat) (2 * k)).bind
      (fun x => some ((ReplaceGate.equivSum G Nat).symm x)) = some (.base g)
    rw [hsum]; rfl
  have hdec_fixed : ∀ t : Nat,
      (Encodable.decode (2 * t + 1) : Option (ReplaceGate G Nat)) = some (.fixed t) := by
    intro t
    have h2 : Nat.bodd (2 * t + 1) = true ∧ Nat.div2 (2 * t + 1) = t :=
      ⟨by simp, by rw [Nat.div2_val]; omega⟩
    have hsum : (Encodable.decode (α := G ⊕ Nat) (2 * t + 1)) = some (.inr t) := by
      rw [Encodable.decode_sum_val, Encodable.decodeSum, h2.1, h2.2]
      simp
    show (Encodable.decode (α := G ⊕ Nat) (2 * t + 1)).bind
      (fun x => some ((ReplaceGate.equivSum G Nat).symm x)) = some (.fixed t)
    rw [hsum]; rfl
  have hreadG : ∀ (gc : GateCode) (c : Call lib wires), readGate lib wires gc = some c →
      readGate lib' wires (2 * gc.1, gc.2) = some (liftG c) := by
    intro gc c hgc
    simp only [readGate, Option.bind_eq_bind, Option.bind_eq_some_iff] at hgc ⊢
    rcases hgc with ⟨g, hg, ord, hord, hfit⟩
    split at hfit
    · rename_i hf; cases hfit
      exact ⟨.base g, hdec_base gc.1 g hg, ord, hord, by simp [lib', replaceLib, hf, liftG]⟩
    · cases hfit
  have hreadGs : ∀ (gcs : List GateCode) (cs : List (Call lib wires)),
      gcs.mapM (readGate lib wires) = some cs →
      (gcs.map fun gc => (2 * gc.1, gc.2)).mapM (readGate lib' wires) = some (cs.map liftG) := by
    intro gcs; induction gcs with
    | nil => intro cs h; simp at h; subst h; rfl
    | cons gc rest ih =>
      intro cs h
      simp only [List.mapM_cons, List.map_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      rcases h with ⟨c, hc, cs', hcs', hsome⟩; cases hsome
      exact ⟨liftG c, hreadG gc c hc, cs'.map liftG, ih cs' hcs', rfl⟩
  have hread_fix : ∀ t : Nat, readGate lib' wires (2 * t + 1, []) =
      some ⟨.fixed t, Equiv.refl _, le_rfl⟩ := by
    intro t; simp [readGate, hdec_fixed t, readOrder, lib', replaceLib]
  rcases raw with ⟨rw', input, prepare, stages, output⟩
  simp only [readCircuit] at hp
  split at hp
  · rename_i hlen_in
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
    rcases hp with ⟨before, hbef, blocks, hblk, out, hout, hpair⟩
    have hrw : rw' = wires := congrArg Sigma.fst hpair
    subst hrw
    have hp_eq : ⟨fun i => input[i.val]'(by rw [hlen_in]; exact i.isLt), before, blocks, out⟩ = p :=
      eq_of_heq (Sigma.mk.inj hpair).2
    subst hp_eq
    have hfold : ∀ (start : Nat) (bcs : List BatchCode) (sts : List (Stage lib V rw'))
        (prepC : List GateCode) (prepG : List (Call lib' rw')),
        bcs.mapM (readBatch lib rw') = some sts →
        prepC.mapM (readGate lib' rw') = some prepG →
        let entries := (zipIdx start bcs).map fun (t, (wd, ab, pl, kind, gs)) =>
          match kind with
          | none => .inl ((2 * t + 1, []) :: gs.map fun gc => (2 * gc.1, gc.2))
          | some v => if 0 < wd then .inr (wd, ab, pl, some v, gs.map fun gc => (2 * gc.1, gc.2))
                      else .inl (gs.map fun gc => (2 * gc.1, gc.2))
        let res := foldReplacedBatchCodes prepC entries
        ∃ (prepG' : List (Call lib' rw')) (sts' : List (Stage lib' V rw')),
          res.1.mapM (readGate lib' rw') = some prepG' ∧
          res.2.mapM (readBatch lib' rw') = some sts' ∧
          (∀ s ∈ sts', s.direct = false ∧ 0 < s.layout.width) ∧
          sts'.length = (sts.filter fun s => !s.direct && decide (0 < s.layout.width)).length ∧
          prepG'.length + (sts'.map fun s => s.gates.length).sum =
            prepG.length + (sts.map fun s => s.gates.length).sum + (sts.filter fun s => s.direct).length := by
      have hmapM_append : ∀ {α β : Type} (f : α → Option β) (xs ys : List α) (ax ay : List β),
          xs.mapM f = some ax → ys.mapM f = some ay → (xs ++ ys).mapM f = some (ax ++ ay) := by
        intro α β f xs ys ax ay hx hy; simp [List.mapM_append, hx, hy]
      intro start bcs; induction bcs generalizing start with
      | nil =>
        intro sts prepC prepG hsts hpc; simp at hsts; subst hsts
        exact ⟨prepG, [], hpc, rfl, by simp, rfl, by simp⟩
      | cons bc rest ih =>
        intro sts prepC prepG hsts hpc
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hsts
        rcases hsts with ⟨st, hst, sts', hsts', hsome⟩; cases hsome
        rcases bc with ⟨wd, ab, pl, kind, gs⟩
        simp only [readBatch] at hst
        split at hst
        · rename_i hfit
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hst
          rcases hst with ⟨ord, hord, kd, hkd, cs, hcs, hst_eq⟩; cases hst_eq
          cases kind with
          | none =>
            simp only [readKind, Option.some.injEq] at hkd; subst hkd
            have hadd : ((2 * start + 1, []) :: gs.map fun gc => (2 * gc.1, gc.2)).mapM (readGate lib' rw') =
                some (⟨.fixed start, Equiv.refl _, le_rfl⟩ :: cs.map liftG) := by
              simp [List.mapM_cons, hread_fix start, hreadGs gs cs hcs]
            obtain ⟨p', s', hp', hs', hall, hsl, hgl⟩ := ih (start + 1) sts' _ _ hsts'
              (hmapM_append _ _ _ _ _ hpc hadd)
            refine ⟨p', s', hp', hs', hall, ?_, ?_⟩
            · simpa [Stage.direct] using hsl
            · let s₀ : Stage lib V rw' := ⟨⟨wd, ab, hfit, ord⟩, .direct, cs⟩
              have hfilt : (s₀ :: sts').filter (fun s => s.direct) = s₀ :: sts'.filter (fun s => s.direct) := rfl
              simp only [List.length_append, List.length_cons, List.length_map] at hgl
              change p'.length + (s'.map fun s => s.gates.length).sum =
                prepG.length + (cs.length + (sts'.map fun s => s.gates.length).sum) +
                  ((s₀ :: sts').filter fun s => s.direct).length
              rw [hfilt, List.length_cons]; omega
          | some v =>
            simp only [readKind, Option.map_eq_some_iff] at hkd
            rcases hkd with ⟨vv, hvv, rfl⟩
            by_cases hwd : 0 < wd
            · obtain ⟨tail, s', htail, hs', hall, hsl, hgl⟩ := ih (start + 1) sts' [] [] hsts' rfl
              have hrb : ∀ tailC, List.mapM (readGate lib' rw') tailC = some tail →
                  readBatch lib' rw' (wd, ab, pl, some v,
                    gs.map (fun gc => (2 * gc.1, gc.2)) ++ tailC) =
                  some ⟨⟨wd, ab, hfit, ord⟩, .verifier vv, cs.map liftG ++ tail⟩ := fun tailC htc => by
                simp only [readBatch, hfit, dite_true, hord, readKind, hvv, Option.map_some,
                  hmapM_append _ _ _ _ _ (hreadGs gs cs hcs) htc]; rfl
              refine ⟨prepG, ⟨⟨wd, ab, hfit, ord⟩, .verifier vv, cs.map liftG ++ tail⟩ :: s',
                by simpa [foldReplacedBatchCodes, zipIdx, hwd] using hpc,
                by simp only [foldReplacedBatchCodes, zipIdx, List.map_cons, hwd, ite_true, List.mapM_cons,
                  hrb _ htail, hs']; rfl,
                fun u hu => by rcases List.mem_cons.mp hu with rfl | hu'
                               · exact ⟨rfl, hwd⟩
                               · exact hall u hu',
                by simp [Stage.direct, hwd, hsl], ?_⟩
              let s₀ : Stage lib V rw' := ⟨⟨wd, ab, hfit, ord⟩, .verifier vv, cs⟩
              have hfilt : (s₀ :: sts').filter (fun s => s.direct) = sts'.filter (fun s => s.direct) := rfl
              simp only [List.length_nil, Nat.zero_add] at hgl
              change prepG.length + ((cs.map liftG ++ tail).length + (s'.map fun s => s.gates.length).sum) =
                prepG.length + (cs.length + (sts'.map fun s => s.gates.length).sum) +
                  ((s₀ :: sts').filter fun s => s.direct).length
              rw [hfilt, List.length_append, List.length_map]; omega
            · obtain ⟨p', s', hp', hs', hall, hsl, hgl⟩ := ih (start + 1) sts' _ _ hsts'
                (hmapM_append _ _ _ _ _ hpc (hreadGs gs cs hcs))
              refine ⟨p', s', by simpa [foldReplacedBatchCodes, zipIdx, hwd] using hp',
                by simpa [foldReplacedBatchCodes, zipIdx, hwd] using hs', hall,
                by simp [Stage.direct, hwd, hsl], ?_⟩
              let s₀ : Stage lib V rw' := ⟨⟨wd, ab, hfit, ord⟩, .verifier vv, cs⟩
              have hfilt : (s₀ :: sts').filter (fun s => s.direct) = sts'.filter (fun s => s.direct) := rfl
              simp only [List.length_append, List.length_map] at hgl
              change p'.length + (s'.map fun s => s.gates.length).sum =
                prepG.length + (cs.length + (sts'.map fun s => s.gates.length).sum) +
                  ((s₀ :: sts').filter fun s => s.direct).length
              rw [hfilt]; omega
        · cases hst
    obtain ⟨prepG', sts', hpg, hsg, hall, hsl, hgl⟩ := hfold 0 stages blocks (prepare.map fun gc => (2 * gc.1, gc.2))
      (before.map liftG) hblk (hreadGs prepare before hbef)
    let rp : Program lib' V rw' := ⟨fun i => input[i.val]'(by rw [hlen_in]; exact i.isLt), prepG', sts', out⟩
    have hpr : rp.paidRounds = sts'.length := by
      have : (Finset.range sts'.length).filter (fun t =>
          (rp.stage t).direct = false ∧ 0 < (rp.stage t).layout.width) = Finset.range sts'.length := by
        apply Finset.filter_true_of_mem; intro t ht
        simp only [rp, Program.stage, List.getElem?_eq_getElem (Finset.mem_range.mp ht), Option.getD_some]
        exact hall _ (List.getElem_mem _)
      simp [Program.paidRounds, rp, this]
    have hpr_orig : (blocks.filter fun s => !s.direct && decide (0 < s.layout.width)).length =
        (⟨fun i => input[i.val]'(by rw [hlen_in]; exact i.isLt), before, blocks, out⟩ : Program lib V rw').paidRounds := by
      have hf := filter_paid_card (⟨fun i => input[i.val]'(by rw [hlen_in]; exact i.isLt), before, blocks, out⟩ : Program lib V rw')
      simpa [paidSchedule] using hf
    refine ⟨rp, ?_, hpr.trans (hsl.trans hpr_orig), hsl.trans hpr_orig, ?_⟩
    · dsimp only [replaceCircuitCode, readCircuit]
      rw [dite_eq_left hlen_in]
      let res := foldReplacedBatchCodes (prepare.map fun gc => (2 * gc.1, gc.2))
        ((zipIdx 0 stages).map fun (t, b) => match b with
          | (wd, ab, pl, kind, gs) => match kind with
            | none => Sum.inl ((2 * t + 1, []) :: gs.map fun gc => (2 * gc.1, gc.2))
            | some v => if 0 < wd then Sum.inr (wd, ab, pl, some v, gs.map fun gc => (2 * gc.1, gc.2))
                        else Sum.inl (gs.map fun gc => (2 * gc.1, gc.2)))
      change Option.bind (res.1.mapM (readGate lib' rw'))
        (fun b => Option.bind (res.2.mapM (readBatch lib' rw'))
          (fun bl => Option.bind (readOutput rw' output)
            (fun rd => (some ⟨rw', Program.mk (fun i => input[i.val]'(by rw [hlen_in]; exact i.isLt)) b bl rd⟩ :
              Option (Σ w, Program lib' V w))))) = some ⟨rw', rp⟩
      rw [hpg, Option.bind_some, hsg, Option.bind_some, hout, Option.bind_some]
    · change prepG'.length + (sts'.map fun s => s.gates.length).sum =
        before.length + (blocks.map fun s => s.gates.length).sum + (blocks.filter fun s => s.direct).length
      rw [hgl, List.length_map]
  · cases hp

/-- M4 (arbitrary-poset gate-level replacement): `replaceProgramWitness` replaces every direct
stage of a `GateQueryProgram lib (WitnessQuestion labels marks) wires` with 1 fixed gate
implementing `z addr.1 = addr.2` and replaces every positive-width paid stage with `cutFn`,
preserving `totalWires = wires`, `schedule = gatePaidSchedule p direct`,
`gateCount = p.gateCount + gateDirectCount p direct`, and exact state agreement with
`WitnessQuestion.monotoneAnswer`. -/
theorem replaceProgramWitness_spec {G S : Type} [PartialOrder S] {lib : Library G}
    {labels marks a wires : Nat}
    (active : S → Fin labels → Prop) (F : S) (i : Fin (a + 1))
    (p : GateQueryProgram lib (WitnessQuestion labels marks) wires)
    (direct : Nat → Bool) (z : Witnesses labels marks)
    (cutFn : (t : Nat) → (s : GateStage lib (WitnessQuestion labels marks) wires) →
      Bits s.layout.addressBits → Fin (a + 2))
    (hdir : ∀ t < p.stages.length, direct t = true → ∀ s, p.stages[t]? = some s →
      ∀ u, ∃ addr, s.decode u = .member addr)
    (hcut : ∀ t < p.stages.length, direct t = false → ∀ s, p.stages[t]? = some s →
      0 < s.layout.width → ∀ u,
        thresholdAnswer i (cutFn t s u) = (s.decode u).monotoneAnswer (· ≤ ·) active F z) :
    let rp := replaceProgramWitness p direct z cutFn
    rp.totalWires = wires ∧
    rp.schedule = gatePaidSchedule p direct ∧
    rp.rounds = (gatePaidSchedule p direct).length ∧
    rp.gateCount = p.gateCount + gateDirectCount p direct ∧
    rp.state (thresholdAnswer i) =
      p.state (fun q => q.monotoneAnswer (· ≤ ·) active F z) := by
  let lib' := replaceWitnessLib lib p (fun _ _ _ => false) z
  let liftG (c : Call lib wires) : Call lib' wires := ⟨.base c.gate, c.order, c.fits⟩
  let entries := (zipIdx 0 p.stages).map fun (t, s) =>
    if direct t then
      (Sum.inl (⟨.fixed t, Equiv.refl _, le_rfl⟩ :: s.gates.map liftG) :
        List (Call lib' wires) ⊕ GateStage lib' (Fin (a + 2)) wires)
    else if 0 < s.layout.width then .inr ⟨s.layout, cutFn t s, s.gates.map liftG⟩
    else .inl (s.gates.map liftG)
  have hsched : entries.filterMap (Sum.elim (fun _ => none) fun s => some s.layout.width) =
      gatePaidSchedule p direct := by
    have hgen : ∀ (es : List (Nat × GateStage lib (WitnessQuestion labels marks) wires)),
        (es.map fun (t, s) =>
          if direct t then (Sum.inl (⟨.fixed t, Equiv.refl _, le_rfl⟩ :: s.gates.map liftG) :
            List (Call lib' wires) ⊕ GateStage lib' (Fin (a + 2)) wires)
          else if 0 < s.layout.width then .inr ⟨s.layout, cutFn t s, s.gates.map liftG⟩
          else .inl (s.gates.map liftG)).filterMap
          (Sum.elim (fun _ => none) fun s => some s.layout.width) =
        (es.filter fun e => !direct e.1 && decide (0 < e.2.layout.width)).map fun e => e.2.layout.width := by
      intro es; induction es with
      | nil => rfl
      | cons e rest ih =>
        rcases e with ⟨t, s⟩
        simp only [List.map_cons, List.filterMap_cons, List.filter_cons]
        cases hd : direct t <;> by_cases hw : 0 < s.layout.width <;> simp [hw, ih]
    exact hgen (zipIdx 0 p.stages)
  have hzip_get : ∀ (start : Nat) (ss : List (GateStage lib (WitnessQuestion labels marks) wires))
      (j : Nat) (hj : j < ss.length),
      (zipIdx start ss)[j]'(by rw [zipIdx_length]; exact hj) = (start + j, ss[j]'hj) := by
    intro start ss; induction ss generalizing start with
    | nil => intro _ hj; simp at hj
    | cons _ _ ihs =>
      intro j hj; cases j with
      | zero => simp [zipIdx]
      | succ j => simp only [zipIdx, List.getElem_cons_succ, ihs (start + 1) j (by simpa using hj)]; congr 1; omega
  have hgc : (entries.map (Sum.elim List.length fun s => s.gates.length)).sum =
      (p.stages.map fun s => s.gates.length).sum + gateDirectCount p direct := by
    have hgen : ∀ (start : Nat) (ss : List (GateStage lib (WitnessQuestion labels marks) wires)),
        (((zipIdx start ss).map fun (t, s) =>
          if direct t then (Sum.inl (⟨.fixed t, Equiv.refl _, le_rfl⟩ :: s.gates.map liftG) :
            List (Call lib' wires) ⊕ GateStage lib' (Fin (a + 2)) wires)
          else if 0 < s.layout.width then .inr ⟨s.layout, cutFn t s, s.gates.map liftG⟩
          else .inl (s.gates.map liftG)).map
          (Sum.elim List.length fun s => s.gates.length)).sum =
        (ss.map fun s => s.gates.length).sum +
          ((Finset.range ss.length).filter fun t => direct (start + t) = true).card := by
      intro start ss; induction ss generalizing start with
      | nil => simp [zipIdx]
      | cons s rest ih =>
        have hcard : ((Finset.range (rest.length + 1)).filter fun t => direct (start + t) = true).card =
            (if direct start then 1 else 0) +
              ((Finset.range rest.length).filter fun t => direct (start + 1 + t) = true).card := by
          have hs : (Finset.range (rest.length + 1)).filter (fun t => direct (start + t) = true) =
              (if direct start then {0} else ∅) ∪
                ((Finset.range rest.length).filter fun t => direct (start + 1 + t) = true).image Nat.succ := by
            ext t; cases t with
            | zero =>
              cases hd0 : direct start <;>
                simp [hd0, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
            | succ t =>
              simp only [Finset.mem_filter, Finset.mem_range, Nat.succ_lt_succ_iff, Finset.mem_union,
                Finset.mem_image, Nat.succ_inj, exists_eq_right, show start + (t + 1) = start + 1 + t by omega]
              cases direct start <;> simp
          rw [hs, Finset.card_union_of_disjoint (by cases direct start <;> simp),
            Finset.card_image_of_injective _ Nat.succ_injective]
          cases direct start <;> simp
        simp only [zipIdx, List.map_cons, List.sum_cons, List.length_cons, hcard, ih (start + 1)]
        cases hd : direct start
        · by_cases hw : 0 < s.layout.width
          · simp only [Bool.false_eq_true, ite_false, hw, ite_true, Sum.elim_inr, List.length_map]; omega
          · simp only [Bool.false_eq_true, ite_false, hw, Sum.elim_inl, List.length_map]; omega
        · simp only [ite_true, Sum.elim_inl, List.length_cons, List.length_map]; omega
    exact by
      have h := hgen 0 p.stages
      simp only [Nat.zero_add] at h
      exact h
  obtain ⟨hrun, hlen0, hsc0⟩ := foldReplacedStages_spec (p.prepare.map liftG) entries (thresholdAnswer i)
    (EuclideanSpace.single p.input 1)
  have hsc_eq : (replaceProgramWitness p direct z cutFn).schedule = gatePaidSchedule p direct := by
    change (foldReplacedStages (p.prepare.map liftG) entries).2.map (fun s => s.layout.width) = _
    rw [hsc0, hsched]
  refine ⟨rfl, hsc_eq, by rw [← hsc_eq]; simp [GateQueryProgram.schedule, GateQueryProgram.rounds], ?_, ?_⟩
  · change (foldReplacedStages (p.prepare.map liftG) entries).1.length +
        ((foldReplacedStages (p.prepare.map liftG) entries).2.map fun s => s.gates.length).sum =
      p.prepare.length + (p.stages.map fun s => s.gates.length).sum + gateDirectCount p direct
    rw [hlen0, hgc, List.length_map]; omega
  change runStages (foldReplacedStages (p.prepare.map liftG) entries).2 (thresholdAnswer i)
    (eval (foldReplacedStages (p.prepare.map liftG) entries).1 (EuclideanSpace.single p.input 1)) = _
  rw [hrun, show eval (p.prepare.map liftG) (EuclideanSpace.single p.input 1) = p.start from
    eval_liftBase (lib := lib) p.prepare (EuclideanSpace.single p.input 1)]
  have hprefix : ∀ (k : Nat), k ≤ p.stages.length →
      (entries.take k).foldl (fun st e => Sum.elim (fun gs => eval gs st)
        (fun s => eval s.gates (s.applyOracle (thresholdAnswer i) st)) e) p.start =
      runStages (p.stages.take k) (fun q => q.monotoneAnswer (· ≤ ·) active F z) p.start := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have hlt : k < p.stages.length := hk
      have hlen_e : k < entries.length := by simp [entries, zipIdx_length, hlt]
      rw [List.take_succ_eq_append_getElem hlen_e, List.take_succ_eq_append_getElem hlt,
        List.foldl_append, List.foldl_cons, List.foldl_nil, runStages, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      change _ = eval (p.stages[k]'hlt).gates ((p.stages[k]'hlt).applyOracle _
        (runStages (p.stages.take k) _ p.start))
      rw [← ih hlt.le]
      have hget : entries[k]'hlen_e =
          let s := p.stages[k]'hlt
          if direct k then (Sum.inl (⟨.fixed k, Equiv.refl _, le_rfl⟩ :: s.gates.map liftG) :
            List (Call lib' wires) ⊕ GateStage lib' (Fin (a + 2)) wires)
          else if 0 < s.layout.width then .inr ⟨s.layout, cutFn k s, s.gates.map liftG⟩
          else .inl (s.gates.map liftG) := by
        dsimp only [entries]; rw [List.getElem_map, hzip_get 0 p.stages k hlt, Nat.zero_add]
      rw [hget]
      set s := p.stages[k]'hlt
      set x := (entries.take k).foldl (fun st e => Sum.elim (fun gs => eval gs st)
        (fun s => eval s.gates (s.applyOracle (thresholdAnswer i) st)) e) p.start
      have hps : p.stages[k]? = some s := List.getElem?_eq_getElem hlt
      have hlift_s : eval (s.gates.map liftG) = eval s.gates := funext fun y => eval_liftBase (lib := lib) s.gates y
      cases hd : direct k
      · by_cases hw : 0 < s.layout.width
        · simp only [Bool.false_eq_true, ite_false, hw, ite_true, Sum.elim_inr, GateStage.applyOracle, hlift_s]
          have hfn : thresholdAnswer i ∘ cutFn k s =
              fun u => (s.decode u).monotoneAnswer (· ≤ ·) active F z := funext fun u => hcut k hlt hd s hps hw u
          exact congrArg (fun fn => eval s.gates (basisRelabel s.layout.basis.symm
            (basisPermutation (batchPermutation fn) (basisRelabel s.layout.basis x)))) hfn
        · simp only [Bool.false_eq_true, ite_false, hw, Sum.elim_inl, GateStage.applyOracle, hlift_s]
          rw [apply_empty_layout s.layout (by omega)]
      · simp only [ite_true, Sum.elim_inl, eval_cons, GateStage.applyOracle, hlift_s]
        congr 1
        refine (eval_full_arity_gate (l := lib') (.fixed k) rfl x).trans ?_
        simp only [lib', replaceWitnessLib, replaceLib, hps]
        have hfn : (fun bits => match s.decode bits with | .member addr => decide (z addr.1 = addr.2) | .nondet _ _ _ => false) =
            fun bits => (s.decode bits).monotoneAnswer (· ≤ ·) active F z := by
          funext bits; obtain ⟨addr, ha⟩ := hdir k hlt hd s hps bits
          simp [ha, WitnessQuestion.monotoneAnswer, WitnessQuestion.monotoneTruth]
        change batchOracleIsometry s.layout (fun bits => match s.decode bits with | .member addr => decide (z addr.1 = addr.2) | .nondet _ _ _ => false) x = _
        rw [hfn]; rfl
  simpa [GateQueryProgram.state, show entries.take p.stages.length = entries from
    List.take_of_length_le (by simp [entries, zipIdx_length])] using hprefix p.stages.length le_rfl

/-- M4 scalar optimum bound: for every `QuantumOracleCircuit.Program` on layer `q`, the
worst-case (witness-averaged) success probability is at most `best + η`, where `best` is the
attained `OP_{2^q - 1}` SDP optimum for the program's paid schedule and `η` is the explicit
replacement loss. -/
theorem program_m4_optimum_bound {G V C : Type} {lib : Library G} {wires : Nat}
    (verifiers : VerifierLibrary V C) (p : Program lib V wires) (q : Nat) (bg : Oracle) :
    ∃ best : ℝ,
      (∀ r, LinearBitAchieves (2 ^ q - 1)
          (fun t => if (p.stage t).direct then 0 else (p.stage t).layout.width)
          p.stages.length r ↔ r ≤ best) ∧
      ∀ rate : ℝ,
        (∀ i : Fin ((2 ^ q - 1) + 1), rate ≤
          ∑ z : Witnesses (2 ^ q - 1) (2 ^ (4 * q)), uniformPrior _ z *
            p.score verifiers q (install q bg (witnessPayload q (OrderedWitness.active i) z))) →
        rate ≤ best + ∑ t ∈ Finset.range p.stages.length,
          2 * Real.sqrt ((p.stage t).layout.width * ((p.stage t).budget verifiers : ℝ) / (2 ^ (4 * q) : Nat)) := by
  obtain ⟨best, _, hopt⟩ := gram_sdp_attains (a := 2 ^ q - 1)
    (width := fun t => if (p.stage t).direct then 0 else (p.stage t).layout.width) (r := p.stages.length)
  refine ⟨best, fun r => gram_sdp_iff_linear_bit.symm.trans (hopt r), fun rate hs => ?_⟩
  have hle := (hopt _).mp (gram_sdp_iff_linear_bit.mpr (program_m4_minimax_transfer verifiers p q bg rate hs))
  linarith

theorem primrec_zipIdx {α : Type} [Primcodable α] : Primrec₂ (zipIdx (α := α)) := by
  have heq : ∀ (start : Nat) (xs : List α),
      zipIdx start xs =
        (xs.foldl (fun (acc : Nat × List (Nat × α)) x => (acc.1 + 1, (acc.1, x) :: acc.2))
          (start, [])).2.reverse := by
    intro start xs
    have hgen : ∀ (ys : List α) (s : Nat) (rev : List (Nat × α)),
        (ys.foldl (fun (acc : Nat × List (Nat × α)) x => (acc.1 + 1, (acc.1, x) :: acc.2)) (s, rev)).2.reverse =
          rev.reverse ++ zipIdx s ys := by
      intro ys; induction ys with
      | nil => intro _ _; simp [zipIdx]
      | cons y rest ih => intro s rev; simp [zipIdx, ih, List.append_assoc]
    simpa using (hgen xs start []).symm
  refine Primrec₂.of_eq (f := fun start xs =>
      (xs.foldl (fun (acc : Nat × List (Nat × α)) x => (acc.1 + 1, (acc.1, x) :: acc.2)) (start, [])).2.reverse)
    ?_ (fun start xs => (heq start xs).symm)
  exact Primrec.list_reverse.comp (Primrec.snd.comp
    (Primrec.list_foldl Primrec.snd (Primrec.pair Primrec.fst (Primrec.const []))
      (Primrec.pair (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))).to₂))

private def replaceFoldStep (acc : List GateCode × List BatchCode) (e : Nat × BatchCode) :
    List GateCode × List BatchCode :=
  let (t, (wd, ab, pl, kind, gs)) := e
  let gs' := gs.map fun gc => (2 * gc.1, gc.2)
  match kind with
  | none => (((2 * t + 1, []) :: gs') ++ acc.1, acc.2)
  | some v => if 0 < wd then ([], (wd, ab, pl, some v, gs' ++ acc.1) :: acc.2)
              else (gs' ++ acc.1, acc.2)

private theorem replaceFold_eq (prep : List GateCode) (stages : List BatchCode) (start : Nat) :
    let liftG (gc : GateCode) : GateCode := (2 * gc.1, gc.2)
    let entries := (zipIdx start stages).map fun (t, (wd, ab, pl, kind, gs)) =>
      match kind with
      | none => (Sum.inl ((2 * t + 1, []) :: gs.map liftG) : List GateCode ⊕ BatchCode)
      | some v => if 0 < wd then .inr (wd, ab, pl, some v, gs.map liftG) else .inl (gs.map liftG)
    let folded := (zipIdx start stages).reverse.foldl replaceFoldStep ([], [])
    foldReplacedBatchCodes prep entries = (prep ++ folded.1, folded.2) := by
  induction stages generalizing prep start with
  | nil => simp [zipIdx, foldReplacedBatchCodes]
  | cons bc rest ih =>
    rcases bc with ⟨wd, ab, pl, kind, gs⟩
    cases kind with
    | none =>
      simp [zipIdx, foldReplacedBatchCodes, ih, replaceFoldStep, List.append_assoc]
    | some v =>
      by_cases hwd : 0 < wd <;>
        simp [zipIdx, foldReplacedBatchCodes, ih, replaceFoldStep, hwd, List.append_assoc]

/-- `replaceCircuitCode` is primitive recursive on `CircuitCode`. -/
theorem primrec_replaceCircuitCode : Primrec replaceCircuitCode := by
  have hliftG : Primrec (fun gc : GateCode => (2 * gc.1, gc.2)) :=
    Primrec.pair (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) Primrec.snd
  have hmapL : Primrec (fun gs : List GateCode => gs.map fun gc => (2 * gc.1, gc.2)) :=
    Primrec.list_map Primrec.id (hliftG.comp Primrec.snd).to₂
  have hstep : Primrec (fun p : (List GateCode × List BatchCode) × (Nat × BatchCode) =>
      replaceFoldStep p.1 p.2) := by
    let P := (List GateCode × List BatchCode) × (Nat × BatchCode)
    let gacc1 : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
    let gacc2 : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
    let gt : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
    let gwd : Primrec (fun p : P => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    let gab : Primrec (fun p : P => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    let gpl : Primrec (fun p : P => p.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    let gkd : Primrec (fun p : P => p.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    let ggs : Primrec (fun p : P => p.2.2.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    unfold replaceFoldStep
    refine (Primrec.option_casesOn gkd
      (Primrec.pair
        (Primrec.list_append.comp
          (Primrec.list_cons.comp
            (Primrec.pair (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) gt)) (Primrec.const []))
            (hmapL.comp ggs))
          gacc1)
        gacc2)
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) (gwd.comp Primrec.fst))
        (Primrec.pair (Primrec.const [])
          (Primrec.list_cons.comp
            (Primrec.pair (gwd.comp Primrec.fst)
              (Primrec.pair (gab.comp Primrec.fst)
                (Primrec.pair (gpl.comp Primrec.fst)
                  (Primrec.pair (Primrec.option_some.comp Primrec.snd)
                    (Primrec.list_append.comp (hmapL.comp (ggs.comp Primrec.fst)) (gacc1.comp Primrec.fst))))))
            (gacc2.comp Primrec.fst)))
        (Primrec.pair (Primrec.list_append.comp (hmapL.comp (ggs.comp Primrec.fst)) (gacc1.comp Primrec.fst))
          (gacc2.comp Primrec.fst))).to₂).of_eq fun p => ?_
    rcases p with ⟨⟨a1, a2⟩, t, wd, ab, pl, (_ | v), gs⟩ <;> rfl
  have hfold : Primrec (fun st : List BatchCode => (zipIdx 0 st).reverse.foldl replaceFoldStep ([], [])) :=
    Primrec.list_foldl
      (Primrec.list_reverse.comp (primrec_zipIdx.comp (Primrec.const 0) Primrec.id))
      (Primrec.const ([], []))
      (hstep.comp Primrec.snd).to₂
  have hst : Primrec (fun raw : CircuitCode => raw.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hres := hfold.comp hst
  refine (Primrec.pair Primrec.fst
    (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.pair
        (Primrec.list_append.comp (hmapL.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.fst.comp hres))
        (Primrec.pair (Primrec.snd.comp hres)
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))).of_eq fun raw => ?_
  rcases raw with ⟨w, inp, pr, st, out⟩
  have hf := replaceFold_eq (pr.map fun gc => (2 * gc.1, gc.2)) st 0
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext (congrArg Prod.fst hf).symm (Prod.ext (congrArg Prod.snd hf).symm rfl)))

/-- Uniform `Nat.Partrec.Code` lift of M4 replacement: any total circuit generator `code` compiles
to a single `Nat.Partrec.Code` `code'` emitting `replaceCircuitCode`, preserving totality,
`paidRounds`, and `gateCount = p.gateCount + directStageCount p` at every `q`. -/
theorem uniform_replace_code {G V : Type} [Encodable G] [Encodable V]
    (lib : Library G) (code : Nat.Partrec.Code) (htot : TotalCircuitCode (V := V) lib code) :
    ∃ code' : Nat.Partrec.Code,
      ∀ q : Nat,
        ∃ (num' : Nat) (raw : CircuitCode),
          num' ∈ code'.eval q ∧
          Encodable.decode num' = some (replaceCircuitCode raw) ∧
          let c := circuitAt (V := V) lib code q
          readCircuit (V := V) lib raw = some c ∧
          ∀ fixedAction : Nat → State c.1 →ₗᵢ[ℂ] State c.1,
            ∃ rp : Program (replaceLib lib c.1 fixedAction) V c.1,
              readCircuit (replaceLib lib c.1 fixedAction) (replaceCircuitCode raw) = some ⟨c.1, rp⟩ ∧
              rp.paidRounds = c.2.paidRounds ∧
              rp.stages.length = c.2.paidRounds ∧
              rp.gateCount = c.2.gateCount + directStageCount c.2 := by
  have hcomp_tr : Computable (fun n : Nat =>
      Option.casesOn (motive := fun _ => Nat) (Encodable.decode n : Option CircuitCode) 0
        (fun raw => Encodable.encode (replaceCircuitCode raw))) :=
    (Primrec.option_casesOn Primrec.decode (Primrec.const 0)
      ((Primrec.encode.comp primrec_replaceCircuitCode).comp Primrec.snd).to₂).to_comp
  obtain ⟨cTr, hcTr⟩ := Nat.Partrec.Code.exists_code.mp hcomp_tr.partrec
  refine ⟨cTr.comp code, fun q => ?_⟩
  obtain ⟨num, raw, ⟨w, p⟩, hmem, hdec, hread⟩ := htot q
  have hca : circuitAt (V := V) lib code q = ⟨w, p⟩ :=
    circuitAt_of_generated lib code q num raw ⟨w, p⟩ hmem hdec hread
  refine ⟨Encodable.encode (replaceCircuitCode raw), raw, ?_, Encodable.encodek _, hca.symm ▸ hread, ?_⟩
  · change _ ∈ (code.eval q).bind cTr.eval
    exact Part.mem_bind_iff.mpr ⟨num, hmem, by
      rw [hcTr]
      have hdn : (Encodable.decode num : Option Nat) = some num := rfl
      simp only [hdn, Part.coe_some, Part.bind_some, Part.mem_map_iff]
      refine ⟨Encodable.encode (replaceCircuitCode raw), ?_, rfl⟩
      show Encodable.encode (replaceCircuitCode raw) ∈
        Part.some (Option.rec 0 (fun val => Encodable.encode (replaceCircuitCode val)) (Encodable.decode num))
      rw [hdec]
      exact Part.mem_some _⟩
  · rw [hca]
    exact readCircuit_replaceCircuitCode hread

end M4Theorems

end NPOracle.OracleDiagonal.QuantumReplace
