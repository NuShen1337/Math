import Theoretical.Quantum.QuantumCompileModel
import Theoretical.Quantum.QuantumCompileGadgets
import Theoretical.Machines.Core.QueryEquivalence
import Theoretical.Quantum.PosetQueryEquivalence
import Theoretical.Quantum.OrderedSpectrumOptimum
import Theoretical.Quantum.OrderedBitPhase
import Theoretical.Quantum.OrderedBitGramSDP
import Theoretical.Quantum.OrderedFixedRoundRate
import Theoretical.Quantum.OrderedBitAdversary
import Theoretical.Quantum.QuantumRoundBounds
import Theoretical.Quantum.GramRealization
import Theoretical.Quantum.OrderedPhase

open scoped BigOperators

namespace NPOracle.QuantumQuery.GateCompile

open GateCircuit OrderedGramSDP OrderedAdversary PhaseGram
open OracleDiagonal.QuantumOracleCircuit (Layout)

section ResourcesAndBasics

variable {G G' Addr Addr' : Type} {lib : Library G} {lib' : Library G'} {wires wires' : Nat}

theorem GateQueryProgram.start_unit (p : GateQueryProgram lib Addr wires) : ‖p.start‖ = 1 := by
  rw [GateQueryProgram.start, eval_norm]
  simp [EuclideanSpace.single, PiLp.norm_single]

theorem GateStage.applyOracle_norm (s : GateStage lib Addr wires) (f : Addr → Bool) (x : State wires) :
    ‖s.applyOracle f x‖ = ‖x‖ := by
  simp [GateStage.applyOracle, basisRelabel_norm]

theorem GateStage.applyOracle_congr (s : GateStage lib Addr wires) {f g : Addr → Bool}
    (h : ∀ u, f (s.decode u) = g (s.decode u)) (x : State wires) :
    s.applyOracle f x = s.applyOracle g x := by
  have hc : f ∘ s.decode = g ∘ s.decode := funext h
  simp [GateStage.applyOracle, hc]

theorem runStages_norm (stages : List (GateStage lib Addr wires)) (f : Addr → Bool) (x : State wires) :
    ‖runStages stages f x‖ = ‖x‖ := by
  induction stages generalizing x with
  | nil => rfl
  | cons s rest ih =>
    simp only [runStages, List.foldl_cons] at ih ⊢
    rw [ih, eval_norm, s.applyOracle_norm]

theorem GateQueryProgram.state_norm (p : GateQueryProgram lib Addr wires) (f : Addr → Bool) :
    ‖p.state f‖ = 1 :=
  (runStages_norm p.stages f p.start).trans p.start_unit

theorem GateQueryProgram.successProb_nonneg (p : GateQueryProgram lib Addr wires)
    (f : Addr → Bool) (goal : Bool) : 0 ≤ p.successProb f goal :=
  eventProbability_nonneg _ _

theorem GateQueryProgram.successProb_le_one (p : GateQueryProgram lib Addr wires)
    (f : Addr → Bool) (goal : Bool) : p.successProb f goal ≤ 1 :=
  eventProbability_le_one _ _ (p.state_norm f)

theorem GateQueryProgram.totalQueries_eq_sum (p : GateQueryProgram lib Addr wires) :
    p.totalQueries = ∑ t ∈ Finset.range p.rounds, p.widthAt t := by
  unfold totalQueries schedule rounds widthAt
  rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

theorem GateQueryProgram.width_le_maxWidth (p : GateQueryProgram lib Addr wires)
    (s : GateStage lib Addr wires) (hs : s ∈ p.stages) : s.layout.width ≤ p.maxWidth := by
  unfold maxWidth schedule
  have hmem : s.layout.width ∈ p.stages.map (fun s => s.layout.width) := List.mem_map.mpr ⟨s, hs, rfl⟩
  generalize p.stages.map (fun s => s.layout.width) = xs at hmem ⊢
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    rcases List.mem_cons.mp hmem with rfl | h'
    · exact le_max_left _ _
    · exact (ih h').trans (le_max_right _ _)

theorem GateQueryProgram.addressBits_le_maxAddressBits (p : GateQueryProgram lib Addr wires)
    (s : GateStage lib Addr wires) (hs : s ∈ p.stages) : s.layout.addressBits ≤ p.maxAddressBits := by
  unfold maxAddressBits
  have hmem : s.layout.addressBits ∈ p.stages.map (fun s => s.layout.addressBits) :=
    List.mem_map.mpr ⟨s, hs, rfl⟩
  generalize p.stages.map (fun s => s.layout.addressBits) = xs at hmem ⊢
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    rcases List.mem_cons.mp hmem with rfl | h'
    · exact le_max_left _ _
    · exact (ih h').trans (le_max_right _ _)

theorem GateQueryProgram.workspaceWires_le_stage (p : GateQueryProgram lib Addr wires)
    (s : GateStage lib Addr wires) (hs : s ∈ p.stages) :
    p.workspaceWires ≤ s.workspaceWires := by
  unfold workspaceWires
  generalize p.stages = xs at hs ⊢
  induction xs with
  | nil => cases hs
  | cons x rest ih =>
    rcases List.mem_cons.mp hs with rfl | h'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h')

theorem GateQueryProgram.rekey_state (p : GateQueryProgram lib Addr wires) (key : Addr → Addr')
    (f : Addr' → Bool) : (p.rekey key).state f = p.state (f ∘ key) := by
  have h : ∀ (ss : List (GateStage lib Addr wires)) (x : State wires),
      runStages (ss.map fun s => ⟨s.layout, key ∘ s.decode, s.gates⟩) f x = runStages ss (f ∘ key) x := by
    intro ss; induction ss with
    | nil => intro _; rfl
    | cons s rest ih => intro x; exact ih _
  exact h p.stages p.start

theorem GateQueryProgram.rekey_resources (p : GateQueryProgram lib Addr wires) (key : Addr → Addr') :
    (p.rekey key).totalWires = p.totalWires ∧
    (p.rekey key).workspaceWires = p.workspaceWires ∧
    (p.rekey key).gateCount = p.gateCount ∧
    (p.rekey key).rounds = p.rounds ∧
    (p.rekey key).schedule = p.schedule ∧
    (p.rekey key).totalQueries = p.totalQueries := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [rekey, workspaceWires]
    induction p.stages with
    | nil => rfl
    | cons s rest ih => exact congrArg (min s.workspaceWires) ih
  · simp [rekey, gateCount, Function.comp_def]
  · simp [rekey, rounds]
  · simp [rekey, schedule, Function.comp_def]
  · simp [totalQueries, rekey, schedule, Function.comp_def]

theorem GateQueryProgram.embed_state (h : wires ≤ wires') (p : GateQueryProgram lib Addr wires)
    (f : Addr → Bool) : (p.embed h).state f = padState h (p.state f) := by
  have hrun : ∀ (ss : List (GateStage lib Addr wires)) (x : State wires),
      runStages (ss.map fun s => ⟨embedLayout h s.layout, s.decode, embedGates h s.gates⟩) f (padState h x) =
        padState h (runStages ss f x) := by
    intro ss; induction ss with
    | nil => intro _; rfl
    | cons s rest ih =>
      intro x
      simp only [List.map_cons, runStages, List.foldl_cons, GateStage.applyOracle] at ih ⊢
      have he : basisRelabel (embedLayout h s.layout).basis.symm
          (basisPermutation (batchPermutation (f ∘ s.decode))
            (basisRelabel (embedLayout h s.layout).basis (padState h x))) =
          padState h (basisRelabel s.layout.basis.symm
            (basisPermutation (batchPermutation (f ∘ s.decode)) (basisRelabel s.layout.basis x))) :=
        embedLayout_applyOracle h s.layout (f ∘ s.decode) x
      rw [show (eval (embedGates h s.gates) _) = eval (embedGates h s.gates)
          (padState h (basisRelabel s.layout.basis.symm
            (basisPermutation (batchPermutation (f ∘ s.decode)) (basisRelabel s.layout.basis x)))) from
        congrArg _ he, eval_embed_padState]
      exact ih _
  unfold GateQueryProgram.state GateQueryProgram.start
  simp only [embed]
  rw [← padState_single h p.input, eval_embed_padState]
  exact hrun p.stages _

theorem GateQueryProgram.embed_successProb (h : wires ≤ wires') (p : GateQueryProgram lib Addr wires)
    (f : Addr → Bool) (goal : Bool) :
    (p.embed h).successProb f goal = p.successProb f goal := by
  unfold successProb read
  rw [embed_state]
  exact eventProbability_padState_read h p.output goal (p.state f)

theorem GateQueryProgram.mapLibLeft_state (p : GateQueryProgram lib Addr wires) (f : Addr → Bool) :
    (p.mapLibLeft lib').state f = p.state f := by
  have hrun : ∀ (ss : List (GateStage lib Addr wires)) (x : State wires),
      runStages (ss.map fun s => ⟨s.layout, s.decode, s.gates.map (liftLeftCall (lib₂ := lib'))⟩) f x =
        runStages ss f x := by
    intro ss; induction ss with
    | nil => intro _; rfl
    | cons s rest ih =>
      intro x
      simp only [List.map_cons, runStages, List.foldl_cons, eval_liftLeft] at ih ⊢
      exact ih _
  unfold state start mapLibLeft
  dsimp only
  rw [eval_liftLeft]
  exact hrun p.stages _

theorem GateQueryProgram.mapLibRight_state (p : GateQueryProgram lib Addr wires) (f : Addr → Bool) :
    (p.mapLibRight lib').state f = p.state f := by
  have hrun : ∀ (ss : List (GateStage lib Addr wires)) (x : State wires),
      runStages (ss.map fun s => ⟨s.layout, s.decode, s.gates.map (liftRightCall (lib₁ := lib'))⟩) f x =
        runStages ss f x := by
    intro ss; induction ss with
    | nil => intro _; rfl
    | cons s rest ih =>
      intro x
      simp only [List.map_cons, runStages, List.foldl_cons, eval_liftRight] at ih ⊢
      exact ih _
  unfold state start mapLibRight
  dsimp only
  rw [eval_liftRight]
  exact hrun p.stages _

private theorem appendFinalGates_spec {H : Type} {l : Library H} {w : Nat}
    (prepare : List (Call l w)) (stages : List (GateStage l Addr w)) (extra : List (Call l w))
    (f : Addr → Bool) (x : State w) :
    let pair := appendFinalGates prepare stages extra
    runStages pair.2 f (eval pair.1 x) = eval extra (runStages stages f (eval prepare x)) ∧
    pair.1.length + (pair.2.map fun s => s.gates.length).sum =
      prepare.length + (stages.map fun s => s.gates.length).sum + extra.length ∧
    pair.2.map (fun s => s.layout.width) = stages.map (fun s => s.layout.width) := by
  induction stages generalizing prepare x with
  | nil => simp [appendFinalGates, runStages]
  | cons s rest ih =>
    cases rest with
    | nil =>
      refine ⟨?_, ?_, ?_⟩
      · simp [appendFinalGates, runStages, eval_append]; rfl
      · simp [appendFinalGates]; omega
      · simp [appendFinalGates]
    | cons s₂ rest₂ =>
      obtain ⟨hrun, hlen, hsched⟩ := ih [] (eval s.gates (s.applyOracle f (eval prepare x)))
      have hfst : (appendFinalGates ([] : List (Call l w)) (s₂ :: rest₂) extra).1 = [] := by
        cases rest₂ <;> rfl
      simp only [appendFinalGates, hfst, List.length_nil, Nat.zero_add, eval_nil] at hrun hlen hsched ⊢
      refine ⟨?_, ?_, ?_⟩
      · simp only [runStages, List.foldl_cons] at hrun ⊢
        exact hrun
      · simp only [List.map_cons, List.sum_cons] at hlen ⊢
        omega
      · simp only [List.map_cons] at hsched ⊢
        exact congrArg (s.layout.width :: ·) hsched

theorem GateQueryProgram.flipOutput_spec (p : GateQueryProgram lib Addr wires)
    (f : Addr → Bool) (goal : Bool) :
    (p.flipOutput).successProb f (!goal) = p.successProb f goal ∧
    (p.flipOutput).gateCount = p.gateCount + 1 ∧
    (p.flipOutput).schedule = p.schedule ∧
    (p.flipOutput).rounds = p.rounds := by
  let base := (p.mapLibLeft elementaryLib).embed (Nat.le_succ wires)
  have hbase_state : base.state f = padState (Nat.le_succ wires) (p.state f) := by
    rw [GateQueryProgram.embed_state, GateQueryProgram.mapLibLeft_state]
  have hbase_gc : base.gateCount = p.gateCount := by
    simp [base, embed, mapLibLeft, gateCount, embedGates, Function.comp_def]
  have hbase_sc : base.schedule = p.schedule := by
    simp [base, embed, mapLibLeft, schedule, embedLayout, Function.comp_def]
  cases ho : base.output with
  | some i =>
    let pair := appendFinalGates base.prepare base.stages [liftRightCall (mkX i)]
    obtain ⟨hrun, hlen, hsc⟩ :=
      appendFinalGates_spec base.prepare base.stages [liftRightCall (mkX i)] f (EuclideanSpace.single base.input 1)
    let q : GateQueryProgram (sumLib lib elementaryLib) Addr (wires + 1) :=
      { input := base.input, prepare := pair.1, stages := pair.2, output := base.output }
    have hfp : p.flipOutput = q := by
      dsimp only [flipOutput]; change (match base.output with | some i => _ | none => _) = q
      rw [ho]; simp only [q, pair, ho, base]
    have hst : q.state f = (mkX i).eval (base.state f) := by
      simpa [q, pair, state, start, eval_cons, eval_nil] using hrun
    have hq_sc : q.schedule = p.schedule := by
      rw [← hbase_sc]; exact hsc
    have hq_gc : q.gateCount = p.gateCount + 1 := by
      have h1 : q.gateCount = pair.1.length + (pair.2.map fun s => s.gates.length).sum := rfl
      have h2 : base.gateCount = base.prepare.length + (base.stages.map fun s => s.gates.length).sum := rfl
      rw [List.length_singleton] at hlen; dsimp only [pair] at h1; omega
    have hq_rd : q.rounds = p.rounds := by
      have := congrArg List.length hq_sc; simpa [rounds, schedule] using this
    rw [hfp]
    refine ⟨?_, hq_gc, hq_sc, hq_rd⟩
    change eventProbability (fun b => q.read b = !goal) (q.state f) = p.successProb f goal
    rw [hst]
    have hread : ∀ b : Bits (wires + 1), q.read b = b i := by
      intro b; simp [q, read, ho]
    have hprob : eventProbability (fun b : Bits (wires + 1) => b i = !goal) ((mkX i).eval (base.state f)) =
        eventProbability (fun b : Bits (wires + 1) => b i = goal) (base.state f) := by
      classical
      unfold eventProbability
      refine Finset.sum_nbij (flipBit i) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by simpa using congrArg (flipBit i) h)
        (fun b _ => ⟨flipBit i b, Finset.mem_univ _, flipBit_self i b⟩) (fun b _ => ?_)
      rw [Call.eval_mkX]
      have hbi : flipBit i b i = !b i := by simp [flipBit]
      cases h : b i <;> cases goal <;> simp [hbi, h]
    simp_rw [hread]
    rw [hprob]
    have hbase_read : (fun b : Bits (wires + 1) => b i = goal) = fun b => base.read b = goal := by
      funext b; simp [read, ho]
    rw [hbase_read]
    change base.successProb f goal = p.successProb f goal
    rw [embed_successProb]
    unfold successProb; rw [mapLibLeft_state]; rfl
  | none =>
    let out : Fin (wires + 1) := ⟨wires, Nat.lt_succ_self wires⟩
    let pair := appendFinalGates base.prepare base.stages [liftRightCall (mkX out)]
    obtain ⟨hrun, hlen, hsc⟩ :=
      appendFinalGates_spec base.prepare base.stages [liftRightCall (mkX out)] f (EuclideanSpace.single base.input 1)
    let q : GateQueryProgram (sumLib lib elementaryLib) Addr (wires + 1) :=
      { input := base.input, prepare := pair.1, stages := pair.2, output := some out }
    have hfp : p.flipOutput = q := by
      dsimp only [flipOutput]; change (match base.output with | some i => _ | none => _) = q
      rw [ho]
    have hpo : p.output = none := by
      cases hp : p.output with
      | none => rfl
      | some j => simp [base, embed, mapLibLeft, hp] at ho
    have hq_sc : q.schedule = p.schedule := by rw [← hbase_sc]; exact hsc
    have hq_gc : q.gateCount = p.gateCount + 1 := by
      have h1 : q.gateCount = pair.1.length + (pair.2.map fun s => s.gates.length).sum := rfl
      have h2 : base.gateCount = base.prepare.length + (base.stages.map fun s => s.gates.length).sum := rfl
      rw [List.length_singleton] at hlen; dsimp only [pair] at h1; omega
    have hq_rd : q.rounds = p.rounds := by
      have := congrArg List.length hq_sc; simpa [rounds, schedule] using this
    rw [hfp]
    refine ⟨?_, hq_gc, hq_sc, hq_rd⟩
    have hst : q.state f = (mkX out).eval (base.state f) := by
      simpa [q, pair, state, start, eval_cons, eval_nil] using hrun
    change eventProbability (fun b : Bits (wires + 1) => b out = !goal) (q.state f) =
      eventProbability (fun b => p.read b = goal) (p.state f)
    rw [show p.read = fun _ => false from funext fun _ => by simp [read, hpo], hst]
    change eventProbability (fun b : Bits (wires + 1) => b out = !goal) ((mkX out).eval (base.state f)) =
      eventProbability (fun _ : Bits wires => false = goal) (p.state f)
    classical
    rw [← eventProbability_padState (Nat.le_succ wires) (fun _ => false = goal) (p.state f), ← hbase_state]
    unfold eventProbability
    refine Finset.sum_nbij (flipBit out) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by simpa using congrArg (flipBit out) h)
      (fun b _ => ⟨flipBit out b, Finset.mem_univ _, flipBit_self out b⟩) (fun b _ => ?_)
    rw [Call.eval_mkX]
    by_cases hc : CleanAbove (m := wires) (flipBit out b)
    · have hbout : flipBit out b out = false := hc out le_rfl
      have hb : b out = true := by simpa [flipBit] using hbout
      cases goal <;> simp [hb]
    · have hz : base.state f (flipBit out b) = 0 := by rw [hbase_state]; exact padState_clean_vanish _ _ hc
      by_cases h1 : b out = !goal <;> by_cases h2 : false = goal <;> simp [hz, h1, h2]

theorem GateQueryProgram.withZeroInput_spec (p : GateQueryProgram lib Addr wires)
    (f : Addr → Bool) :
    (p.withZeroInput).state f = p.state f ∧
    (p.withZeroInput).gateCount ≤ p.gateCount + wires ∧
    (p.withZeroInput).schedule = p.schedule := by
  have hinit : eval ((setConstBits id p.input).map (liftRightCall (lib₁ := lib)))
      (EuclideanSpace.single (fun _ : Fin wires => false) 1) =
      EuclideanSpace.single p.input 1 := by
    rw [eval_liftRight]
    apply PiLp.ext; intro b
    rw [setConstBits_actsAs id p.input Function.injective_id _ (fun _ h => (h trivial).elim) b]
    simp only [decide_true, ite_true, EuclideanSpace.single, PiLp.single_apply]
    have hiff : ∀ w : Fin wires,
        ((if h : ∃ i : Fin wires, i = w then Bool.xor (b w) (p.input h.choose) else b w) = false) ↔
          b w = p.input w := by
      intro w
      have hex : ∃ i : Fin wires, i = w := ⟨w, rfl⟩
      rw [dite_eq_left hex, hex.choose_spec]
      cases b w <;> cases p.input w <;> decide
    have hiff' : (fun w : Fin wires => if h : ∃ i : Fin wires, i = w then Bool.xor (b w) (p.input h.choose) else b w) =
        (fun _ => false) ↔ b = p.input := by
      simp only [funext_iff, hiff]
    by_cases hbi : b = p.input
    · simp [hbi]
    · simp only [hbi, ite_false]
      have hne : (fun w : Fin wires => b w ^^ p.input w) ≠ fun _ => false := by
        intro h; apply hbi; funext w
        have := congrFun h w; cases b w <;> cases p.input w <;> simp_all
      simpa using hne
  refine ⟨?_, ?_, ?_⟩
  · change runStages (p.mapLibLeft elementaryLib).stages f
      (eval (((setConstBits id p.input).map (liftRightCall (lib₁ := lib))) ++
        (p.mapLibLeft elementaryLib).prepare) (EuclideanSpace.single (fun _ => false) 1)) = p.state f
    rw [eval_append, hinit]
    exact p.mapLibLeft_state f
  · have hlen := setConstBits_length id p.input
    simp only [withZeroInput, gateCount, mapLibLeft, List.length_append, List.length_map,
      List.map_map, Function.comp_def]
    omega
  · simp [withZeroInput, schedule, mapLibLeft, Function.comp_def]

end ResourcesAndBasics

section ToPlan

variable {G Addr : Type} {lib : Library G} {wires : Nat}

private def emptyBatch (Addr B : Type) : Batch Addr B 0 where
  Label := PEmpty
  Work := B
  layout :=
    { toFun := fun b => (Fin.elim0, Fin.elim0, b)
      invFun := fun z => z.2.2
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext (funext fun i => i.elim0) (Prod.ext (funext fun i => i.elim0) rfl) }
  key := PEmpty.elim

/-- Embed any `GateQueryProgram` into the repository's abstract `QuantumQuery.Plan`
with the exact same round schedule and acceptance probabilities. -/
noncomputable def GateQueryProgram.toPlan (p : GateQueryProgram lib Addr wires) :
    Plan Addr (Bits wires) p.widthAt where
  initial := p.start
  initial_unit := p.start_unit
  batch t :=
    match h : p.stages[t]? with
    | none => (show 0 = p.widthAt t by simp [widthAt, h]) ▸ emptyBatch Addr (Bits wires)
    | some s =>
      (show s.layout.width = p.widthAt t by simp [widthAt, h]) ▸
        ⟨Bits s.layout.addressBits, Bits s.workspaceWires, s.layout.basis, s.decode⟩
  post t :=
    match p.stages[t]? with
    | none => id
    | some s => eval s.gates
  post_isometry t := by
    cases p.stages[t]? with
    | none => exact isometry_id
    | some s => exact eval_isometry s.gates
  post_zero t := by
    cases p.stages[t]? with
    | none => rfl
    | some s => exact eval_zero s.gates
  output := p.read

/-- The inter-stage operations of `toPlan` are complex-linear isometries. -/
theorem GateQueryProgram.toPlan_linear_post (p : GateQueryProgram lib Addr wires) :
    ∃ gates : Nat → (State wires →ₗᵢ[ℂ] State wires),
      ∀ t x, gates t x = p.toPlan.post t x := by
  refine ⟨fun t => match p.stages[t]? with | none => LinearIsometry.id | some s => evalLinearIsometry s.gates,
    fun t x => ?_⟩
  cases h : p.stages[t]? <;> simp [toPlan, h, evalLinearIsometry]

theorem GateQueryProgram.toPlan_state (p : GateQueryProgram lib Addr wires) (f : Addr → Bool) :
    p.toPlan.state p.rounds f = p.state f := by
  have hprefix : ∀ (k : Nat), k ≤ p.stages.length →
      p.toPlan.state k f = runStages (p.stages.take k) f p.start := by
    intro k hk
    induction k with
    | zero => simp [Plan.state, runPrefix, runStages, toPlan]
    | succ k ih =>
      have hlt : k < p.stages.length := hk
      have hget : p.stages[k]? = some p.stages[k] := List.getElem?_eq_getElem hlt
      rw [List.take_succ_eq_append_getElem hlt]
      simp only [Plan.state, runPrefix, runStages, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
      rw [ih hlt.le]
      set x := (p.stages.take k).foldl (fun st s => eval s.gates (s.applyOracle f st)) p.start
      let s := p.stages[k]
      have hcast : ∀ {w₁ w₂ : Nat} (hw : w₁ = w₂) (b : Batch Addr (Bits wires) w₁),
          basisRelabel (hw ▸ b : Batch Addr (Bits wires) w₂).layout.symm
            (basisPermutation (batchPermutation (f ∘ (hw ▸ b : Batch Addr (Bits wires) w₂).key))
              (basisRelabel (hw ▸ b : Batch Addr (Bits wires) w₂).layout x)) =
          basisRelabel b.layout.symm
            (basisPermutation (batchPermutation (f ∘ b.key)) (basisRelabel b.layout x)) := by
        intro w₁ w₂ hw b; subst hw; rfl
      have hb : p.toPlan.batch k =
          (show s.layout.width = p.widthAt k by simp [widthAt, hget, s]) ▸
            (⟨Bits s.layout.addressBits, Bits s.workspaceWires, s.layout.basis, s.decode⟩ :
              Batch Addr (Bits wires) s.layout.width) := by
        dsimp only [toPlan]
        split
        · rename_i h'; rw [h'] at hget; cases hget
        · rename_i s' h'; rw [h'] at hget; cases hget; rfl
      have hp : p.toPlan.post k = eval s.gates := by simp [toPlan, hget, s]
      change p.toPlan.post k (basisRelabel (p.toPlan.batch k).layout.symm
        (basisPermutation (batchPermutation (f ∘ (p.toPlan.batch k).key))
          (basisRelabel (p.toPlan.batch k).layout x))) = eval s.gates (s.applyOracle f x)
      rw [hp, hb, hcast (show s.layout.width = p.widthAt k by simp [widthAt, hget, s])]
      rfl
  simpa [rounds, state] using hprefix p.stages.length le_rfl

theorem GateQueryProgram.toPlan_widthAt_eq_stopped (p : GateQueryProgram lib Addr wires) :
    stoppedWidth p.widthAt p.rounds = p.widthAt := by
  funext t
  by_cases ht : t < p.rounds
  · simp [stoppedWidth, ht]
  · simp [stoppedWidth, ht, widthAt, List.getElem?_eq_none (Nat.le_of_not_lt ht)]

theorem GateQueryProgram.achieves_of_program {S : Type} (p : GateQueryProgram lib Addr wires)
    (answer : S → Addr → Bool) (goal : S → Bool) (rate : ℝ)
    (hs : ∀ s, rate ≤ p.successProb (answer s) (goal s)) :
    Achieves answer goal p.widthAt p.rounds rate :=
  ⟨Bits wires, inferInstance, p.toPlan, fun s => by
    rw [p.toPlan_state]
    exact hs s⟩

private theorem plan_cast_eq {Addr B : Type} [Fintype B] {w₁ w₂ : Nat → Nat}
    (hw : w₁ = w₂) (P : Plan Addr B w₁) (r : Nat) (f : Addr → Bool) (goal : Bool) (t : Nat) (x : EuclideanSpace ℂ B) :
    eventProbability (fun b => (hw ▸ P : Plan Addr B w₂).output b = goal) ((hw ▸ P : Plan Addr B w₂).state r f) =
      eventProbability (fun b => P.output b = goal) (P.state r f) ∧
    (hw ▸ P : Plan Addr B w₂).post t x = P.post t x := by
  subst hw; exact ⟨rfl, rfl⟩

theorem linearBitAchieves_of_program {a : Nat} (p : GateQueryProgram lib (Fin (a + 2)) wires)
    (rate : ℝ) (hs : ∀ i : Fin (a + 1), rate ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    LinearBitAchieves a p.widthAt p.rounds rate := by
  obtain ⟨gates, hgates⟩ := p.toPlan_linear_post
  let Q : Plan (Fin (a + 2)) (Bits wires) (stoppedWidth p.widthAt p.rounds) :=
    p.toPlan_widthAt_eq_stopped.symm ▸ p.toPlan
  refine ⟨Bits wires, inferInstance, Q, ⟨gates, fun t _ x => ?_⟩, fun i => ?_⟩
  · rw [(plan_cast_eq p.toPlan_widthAt_eq_stopped.symm p.toPlan p.rounds (thresholdAnswer 0) false t x).2]
    exact hgates t x
  · rw [(plan_cast_eq p.toPlan_widthAt_eq_stopped.symm p.toPlan p.rounds (thresholdAnswer i) (parityLabel i) 0 p.start).1,
      p.toPlan_state]
    exact hs i

theorem linearBitAchieves_of_gateAchieves {a r : Nat} {width : Nat → Nat} {rate : ℝ}
    (h : GateAchieves lib (thresholdAnswer (a := a)) parityLabel width r rate) :
    LinearBitAchieves a width r rate := by
  obtain ⟨wires, p, hr, hw, hs⟩ := h
  subst hr
  exact gram_sdp_iff_linear_bit.mp
    ((gram_sdp_schedule_congr hw).mp (gram_sdp_iff_linear_bit.mpr (linearBitAchieves_of_program p rate hs)))

end ToPlan

section PhaseBitEquivalence

private theorem applyHadamard_bitFlip {w : Nat} (t : Fin w) (c : Bool) (ψ : State w) (b : Bits w) :
    ((mkH t).eval (WithLp.toLp 2 fun u => ψ (if c then flipBit t u else u))) b =
      if c && b t then -((mkH t).eval ψ b) else (mkH t).eval ψ b := by
  rw [Call.eval_mkH, Call.eval_mkH]
  cases c
  · simp
  · have huf : flipBit t (Function.update b t false) = Function.update b t true := by
      simp [flipBit]
    have hut : flipBit t (Function.update b t true) = Function.update b t false := by
      simp [flipBit]
    change (if b t then ψ (flipBit t (Function.update b t false)) - ψ (flipBit t (Function.update b t true))
      else ψ (flipBit t (Function.update b t false)) + ψ (flipBit t (Function.update b t true))) / _ = _
    rw [huf, hut]
    cases b t <;> simp <;> ring

/-- Conjugating a bit-query stage by Hadamard gates on its `width` target wires implements
the exact controlled phase-query stage. -/
theorem targetHadamards_conjugate {G Addr : Type} {lib : Library G} {w : Nat}
    (s : GateStage lib Addr w) (f : Addr → Bool) (ψ : State w) :
    eval (targetHadamards s.layout) (s.applyOracle f (eval (targetHadamards s.layout) ψ)) =
      s.applyPhaseOracle f ψ := by
  let tgt (i : Fin s.layout.width) : Fin w :=
    s.layout.order ⟨s.layout.width * s.layout.addressBits + i.val,
      lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) s.layout.fits⟩
  let addrBit (i : Fin s.layout.width) (b : Bits w) : Bool :=
    f (s.decode ((s.layout.basis b).1 i))
  have htgt_inj : Function.Injective tgt := fun i j hij => by
    have hv := congrArg Fin.val (s.layout.order.injective hij); dsimp at hv; exact Fin.ext (by omega)
  have haddr_indep : ∀ (i j : Fin s.layout.width) (b : Bits w) (v : Bool),
      addrBit i (Function.update b (tgt j) v) = addrBit i b := by
    intro i j b v; dsimp only [addrBit]; congr 2; funext k
    rw [layout_basis_addr, layout_basis_addr]
    refine Function.update_of_ne (fun he => ?_) _ _
    have hv := congrArg Fin.val (s.layout.order.injective he)
    dsimp at hv; have := (finProdFinEquiv (i, k)).isLt; omega
  have hfold_addr_indep : ∀ (xs : List (Fin s.layout.width)) (i : Fin s.layout.width) (u : Bits w),
      addrBit i (condFlipList xs addrBit tgt u) = addrBit i u := by
    intro xs i u; induction xs with
    | nil => rfl
    | cons j rs ihr =>
      change addrBit i (condFlip (addrBit j) (tgt j) (condFlipList rs addrBit tgt u)) = _
      dsimp only [condFlip]; split <;> [exact (haddr_indep _ _ _ _).trans ihr; exact ihr]
  have hfold_upd : ∀ (xs : List (Fin s.layout.width)) (i : Fin s.layout.width) (b : Bits w) (v : Bool),
      i ∉ xs → condFlipList xs addrBit tgt (Function.update b (tgt i) v) =
        Function.update (condFlipList xs addrBit tgt b) (tgt i) v := by
    intro xs i b v hni; induction xs with
    | nil => rfl
    | cons j rs ihr =>
      have hij : i ≠ j := fun h => hni (h ▸ List.mem_cons_self)
      have hne : tgt j ≠ tgt i := fun h => hij (htgt_inj h).symm
      change condFlip (addrBit j) (tgt j) (condFlipList rs addrBit tgt (Function.update b (tgt i) v)) =
        Function.update (condFlip (addrBit j) (tgt j) (condFlipList rs addrBit tgt b)) (tgt i) v
      rw [ihr (fun h => hni (List.mem_cons_of_mem _ h))]
      dsimp only [condFlip]; rw [haddr_indep j i _ v]
      split
      · funext u; by_cases hui : u = tgt i
        · subst hui; simp [flipBit, hne.symm]
        · by_cases huj : u = tgt j
          · subst huj; simp [flipBit, hui]
          · simp [flipBit, hui, huj]
      · rfl
  have hh_pair : ∀ (a b : Fin w), a ≠ b → ∀ z : State w,
      (mkH a).eval ((mkH b).eval z) = (mkH b).eval ((mkH a).eval z) := by
    intro a b hne z; apply PiLp.ext; intro u
    rw [Call.eval_mkH, Call.eval_mkH, Call.eval_mkH, Call.eval_mkH, Call.eval_mkH, Call.eval_mkH]
    simp only [Function.update_of_ne hne, Function.update_of_ne hne.symm]
    have huc (v₁ v₂ : Bool) : Function.update (Function.update u a v₁) b v₂ =
        Function.update (Function.update u b v₂) a v₁ := by
      funext w; by_cases ha : w = a <;> by_cases hb : w = b
      · exact (hne (ha.symm.trans hb)).elim
      · subst ha; simp [Function.update, hne]
      · subst hb; simp [Function.update, hne.symm]
      · simp [Function.update, ha, hb]
    rw [huc false false, huc false true, huc true false, huc true true]
    cases u a <;> cases u b <;> simp <;> ring
  have hh_comm_list : ∀ (xs : List (Fin s.layout.width)) (i : Fin s.layout.width), i ∉ xs →
      ∀ y : State w, (mkH (tgt i)).eval (eval (xs.map fun j => mkH (tgt j)) y) =
        eval (xs.map fun j => mkH (tgt j)) ((mkH (tgt i)).eval y) := by
    intro xs i hni; induction xs with
    | nil => intro _; rfl
    | cons j rs ihr =>
      intro y
      have hne : tgt i ≠ tgt j := fun h => hni (htgt_inj h ▸ List.mem_cons_self)
      simp only [List.map_cons, eval_cons]
      rw [ihr (fun h => hni (List.mem_cons_of_mem _ h)), hh_pair _ _ hne]
  have hphase_single : ∀ (i j : Fin s.layout.width), i ≠ j → ∀ z : State w,
      (mkH (tgt j)).eval (phaseState (fun b => b (tgt i) && addrBit i b) z) =
        phaseState (fun b => b (tgt i) && addrBit i b) ((mkH (tgt j)).eval z) := by
    intro i j hij z
    have hne : tgt i ≠ tgt j := fun h => hij (htgt_inj h)
    apply PiLp.ext; intro b
    rw [Call.eval_mkH]
    change _ = if b (tgt i) && addrBit i b then -((mkH (tgt j)).eval z b) else (mkH (tgt j)).eval z b
    rw [Call.eval_mkH]
    change (if b (tgt j) then _ else _) / _ = _
    simp only [phaseState, Function.update_of_ne hne, haddr_indep i j b false, haddr_indep i j b true]
    cases b (tgt i) && addrBit i b <;> cases b (tgt j) <;> simp <;> ring
  have hphase_comm : ∀ (xs : List (Fin s.layout.width)) (i : Fin s.layout.width), i ∉ xs →
      ∀ y : State w, eval (xs.map fun j => mkH (tgt j)) (phaseState (fun b => b (tgt i) && addrBit i b) y) =
        phaseState (fun b => b (tgt i) && addrBit i b) (eval (xs.map fun j => mkH (tgt j)) y) := by
    intro xs i hni; induction xs with
    | nil => intro _; rfl
    | cons j rs ihr =>
      intro y
      have hij : i ≠ j := fun h => hni (h ▸ List.mem_cons_self)
      simp only [List.map_cons, eval_cons]
      rw [hphase_single i j hij, ihr (fun h => hni (List.mem_cons_of_mem _ h))]
  have hfold_parity_inv : ∀ (xs : List (Fin s.layout.width)) (i : Fin s.layout.width) (b : Bits w) (v : Bool),
      i ∉ xs → xs.foldr (fun j acc => Bool.xor (Function.update b (tgt i) v (tgt j) &&
          addrBit j (Function.update b (tgt i) v)) acc) false =
        xs.foldr (fun j acc => Bool.xor (b (tgt j) && addrBit j b) acc) false := by
    intro xs i b v hni; induction xs with
    | nil => rfl
    | cons j rs ihr =>
      have hne : tgt j ≠ tgt i := fun h => hni (htgt_inj h ▸ List.mem_cons_self)
      simp only [List.foldr_cons, Function.update_of_ne hne, haddr_indep j i b v,
        ihr (fun h => hni (List.mem_cons_of_mem _ h))]
  have hstep : ∀ (xs : List (Fin s.layout.width)) (x : State w), xs.Nodup →
      eval (xs.map fun i => mkH (tgt i))
        (WithLp.toLp 2 fun b =>
          eval (xs.map fun i => mkH (tgt i)) x (condFlipList xs addrBit tgt b)) =
      phaseState (fun b => xs.foldr (fun i acc => Bool.xor (b (tgt i) && addrBit i b) acc) false) x := by
    intro xs; induction xs with
    | nil => intro x _; apply PiLp.ext; intro b; simp [phaseState, condFlipList]
    | cons i rest ih =>
      intro x hnd
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, eval_cons, List.foldr_cons]
      have hcomm : ∀ (y : State w),
          (mkH (tgt i)).eval (WithLp.toLp 2 fun b =>
            y (condFlip (addrBit i) (tgt i) (condFlipList rest addrBit tgt b))) =
          phaseState (fun b => b (tgt i) && addrBit i b)
            ((mkH (tgt i)).eval (WithLp.toLp 2 fun b => y (condFlipList rest addrBit tgt b))) := by
        intro y; apply PiLp.ext; intro b
        have h1 := applyHadamard_bitFlip (tgt i) (addrBit i b)
          (WithLp.toLp 2 fun u => y (condFlipList rest addrBit tgt u)) b
        have hpair : ∀ v : Bool,
            condFlip (addrBit i) (tgt i) (condFlipList rest addrBit tgt (Function.update b (tgt i) v)) =
            condFlipList rest addrBit tgt (if addrBit i b then flipBit (tgt i) (Function.update b (tgt i) v)
              else Function.update b (tgt i) v) := by
          intro v; dsimp only [condFlip]; rw [hfold_addr_indep, haddr_indep]
          cases addrBit i b
          · rfl
          · simp only [ite_true, flipBit, Function.update_self, Function.update_idem]
            rw [hfold_upd rest i b v hnd.1, hfold_upd rest i b (!v) hnd.1,
              Function.update_self, Function.update_idem]
        have hmatch : (mkH (tgt i)).eval (WithLp.toLp 2 fun u =>
            y (condFlip (addrBit i) (tgt i) (condFlipList rest addrBit tgt u))) b =
            (mkH (tgt i)).eval (WithLp.toLp 2 fun u =>
              y (condFlipList rest addrBit tgt (if addrBit i b then flipBit (tgt i) u else u))) b := by
          rw [Call.eval_mkH, Call.eval_mkH]
          change (if b (tgt i) then _ else _) / _ = (if b (tgt i) then _ else _) / _
          simp only [hpair]
        rw [hmatch, h1]
        change (if addrBit i b && b (tgt i) then _ else _) = (if b (tgt i) && addrBit i b then _ else _)
        rw [Bool.and_comm]
      have hpc : ∀ z : State w,
          (mkH (tgt i)).eval (phaseState (fun b => rest.foldr (fun j acc => Bool.xor (b (tgt j) && addrBit j b) acc) false) z) =
          phaseState (fun b => rest.foldr (fun j acc => Bool.xor (b (tgt j) && addrBit j b) acc) false) ((mkH (tgt i)).eval z) := by
        intro z; apply PiLp.ext; intro b
        rw [Call.eval_mkH]
        change _ = if rest.foldr _ false then -((mkH (tgt i)).eval z b) else (mkH (tgt i)).eval z b
        rw [Call.eval_mkH]
        change (if b (tgt i) then _ else _) / _ = _
        simp only [phaseState, hfold_parity_inv rest i b false hnd.1, hfold_parity_inv rest i b true hnd.1]
        cases rest.foldr (fun j acc => Bool.xor (b (tgt j) && addrBit j b) acc) false <;>
          cases b (tgt i) <;> simp <;> ring
      change eval (rest.map fun j => mkH (tgt j)) ((mkH (tgt i)).eval (WithLp.toLp 2 fun b =>
        eval (rest.map fun j => mkH (tgt j)) ((mkH (tgt i)).eval x)
          (condFlip (addrBit i) (tgt i) (condFlipList rest addrBit tgt b)))) = _
      rw [hcomm, hphase_comm rest i hnd.1, ← hh_comm_list rest i hnd.1, ih _ hnd.2, hpc,
        elementary_call_self_inverse]
      apply PiLp.ext; intro b
      cases h1 : b (tgt i) <;> cases h2 : addrBit i b <;>
        cases h3 : rest.foldr (fun j acc => Bool.xor (b (tgt j) && addrBit j b) acc) false <;>
        simp [phaseState, h1, h2, h3]
  have hmap : targetHadamards s.layout = (List.finRange s.layout.width).map fun i => mkH (tgt i) := by
    simp [targetHadamards, tgt, List.ofFn_eq_map]
  have horacle : ∀ x : State w, s.applyOracle f x = WithLp.toLp 2 fun b =>
      x (condFlipList (List.finRange s.layout.width) addrBit tgt b) := by
    intro x; apply PiLp.ext; intro b
    change x (s.layout.basis.symm (batchFlip (f ∘ s.decode) (s.layout.basis b))) = _
    apply congrArg x; apply s.layout.basis.injective; rw [Equiv.apply_symm_apply]
    have hfold_spec := condFlipList_spec (List.finRange s.layout.width) (List.nodup_finRange _)
      addrBit tgt htgt_inj (fun i j c => haddr_indep i j c (!c (tgt j))) b
    refine Prod.ext (funext fun lane => funext fun j => ?_)
      (Prod.ext (funext fun lane => ?_) (funext fun r => ?_))
    · simp only [batchFlip, layout_basis_addr]
      rw [hfold_spec, dite_eq_right]; rintro ⟨ln, _, he⟩
      have hv := congrArg Fin.val (s.layout.order.injective he)
      dsimp at hv; have := (finProdFinEquiv (lane, j)).isLt; omega
    · simp only [batchFlip, layout_basis_tgt]
      change Bool.xor (b (tgt lane)) (addrBit lane b) = _
      rw [hfold_spec (tgt lane)]
      have hex : ∃ ln ∈ List.finRange s.layout.width, tgt ln = tgt lane := ⟨lane, List.mem_finRange _, rfl⟩
      rw [dite_eq_left hex, htgt_inj hex.choose_spec.2]
    · simp only [batchFlip, layout_basis_work]
      rw [hfold_spec, dite_eq_right]; rintro ⟨ln, _, he⟩
      have hv := congrArg Fin.val (s.layout.order.injective he)
      have := ln.isLt; dsimp at hv; omega
  rw [hmap, horacle, hstep (List.finRange s.layout.width) ψ (List.nodup_finRange _)]
  apply PiLp.ext; intro b
  simp only [GateStage.applyPhaseOracle, responseParity, List.ofFn_eq_map, List.foldr_map,
    layout_basis_tgt]
  rfl

private theorem wrapStageOracles_spec {H Addr : Type} {l : Library H} {w : Nat}
    (pre post : GateStage l Addr w → List (Call l w))
    (op₁ op₂ : GateStage l Addr w → State w → State w)
    (hop : ∀ (s : GateStage l Addr w) (gs : List (Call l w)), op₁ { s with gates := gs } = op₁ s)
  (hconj : ∀ s x, eval (post s) (op₁ s (eval (pre s) x)) = op₂ s x) :
    ∀ (ss : List (GateStage l Addr w)) (x : State w),
      let pair := wrapStageOracles pre post ss
      pair.2.foldl (fun st s => eval s.gates (op₁ s st)) (eval pair.1 x) =
        ss.foldl (fun st s => eval s.gates (op₂ s st)) x ∧
      pair.1.length + (pair.2.map fun s => s.gates.length).sum =
        (ss.map fun s => (pre s).length + (post s).length + s.gates.length).sum ∧
      pair.2.map (fun s => s.layout.width) = ss.map (fun s => s.layout.width)
  | [], _ => by simp [wrapStageOracles]
  | [s], x => by
    refine ⟨?_, ?_, ?_⟩
    · simp only [wrapStageOracles, List.foldl_cons, List.foldl_nil, eval_append, hop, hconj]
    · simp [wrapStageOracles]; omega
    · simp [wrapStageOracles]
  | s :: s₂ :: rest, x => by
    obtain ⟨hrun, hlen, hsc⟩ := wrapStageOracles_spec pre post op₁ op₂ hop hconj (s₂ :: rest)
      (eval s.gates (op₂ s x))
    refine ⟨?_, ?_, ?_⟩
    · simp only [wrapStageOracles, List.foldl_cons, eval_append, hop, hconj] at hrun ⊢
      exact hrun
    · simp only [wrapStageOracles, List.map_cons, List.sum_cons, List.length_append] at hlen ⊢; omega
    · simp only [wrapStageOracles, List.map_cons] at hsc ⊢; exact congrArg (s.layout.width :: ·) hsc

/-- Bit-query execution of `p.conjugateResponseHadamards` equals phase-query execution of `p`,
with exactly `2 * p.totalQueries` extra `H` gates, `0` extra wires, and identical schedule. -/
theorem GateQueryProgram.conjugateResponseHadamards_spec {G Addr : Type} {lib : Library G} {w : Nat}
    (p : GateQueryProgram lib Addr w) (f : Addr → Bool) :
    (p.conjugateResponseHadamards).state f = p.phaseStateFinal f ∧
    (p.conjugateResponseHadamards).gateCount = p.gateCount + 2 * p.totalQueries ∧
    (p.conjugateResponseHadamards).schedule = p.schedule := by
  let base := p.mapLibLeft elementaryLib
  let wrap (s : GateStage (sumLib lib elementaryLib) Addr w) :=
    (targetHadamards s.layout).map (liftRightCall (lib₁ := lib))
  obtain ⟨hrun, hlen, hsc⟩ := wrapStageOracles_spec wrap wrap
    (fun s x => s.applyOracle f x) (fun s x => s.applyPhaseOracle f x)
    (fun _ _ => rfl)
    (fun s x => by simp only [wrap, eval_liftRight]; exact targetHadamards_conjugate s f x)
    base.stages base.start
  have hphase_eq : runPhaseStages base.stages f base.start = p.phaseStateFinal f := by
    have h : ∀ (ss : List (GateStage lib Addr w)) (x : State w),
        runPhaseStages (ss.map fun s => ⟨s.layout, s.decode, s.gates.map (liftLeftCall (lib₂ := elementaryLib))⟩) f x =
          runPhaseStages ss f x := by
      intro ss; induction ss with
      | nil => intro _; rfl
      | cons _ _ ih => intro x; simp only [List.map_cons, runPhaseStages, List.foldl_cons, eval_liftLeft] at ih ⊢; exact ih _
    unfold phaseStateFinal base mapLibLeft start
    dsimp only; rw [eval_liftLeft]; exact h p.stages _
  have hsum_eq : (base.stages.map fun s => (wrap s).length + (wrap s).length + s.gates.length).sum =
      (p.stages.map fun s => s.gates.length).sum + 2 * p.totalQueries := by
    unfold base mapLibLeft totalQueries schedule wrap targetHadamards
    induction p.stages with
    | nil => simp
    | cons s rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_map, List.length_ofFn] at ih ⊢
      omega
  refine ⟨?_, ?_, ?_⟩
  · change runStages (wrapStageOracles wrap wrap base.stages).2 f
      (eval (base.prepare ++ (wrapStageOracles wrap wrap base.stages).1) (EuclideanSpace.single base.input 1)) = _
    rw [eval_append]
    exact hrun.trans hphase_eq
  · simp only [conjugateResponseHadamards, gateCount, List.length_append]
    have hlen' : (wrapStageOracles wrap wrap base.stages).1.length +
        ((wrapStageOracles wrap wrap base.stages).2.map fun s => s.gates.length).sum =
        (base.stages.map fun s => (wrap s).length + (wrap s).length + s.gates.length).sum := hlen
    have hb : base.prepare.length = p.prepare.length := by simp [base, mapLibLeft]
    change base.prepare.length + (wrapStageOracles wrap wrap base.stages).1.length +
        ((wrapStageOracles wrap wrap base.stages).2.map fun s => s.gates.length).sum =
      p.prepare.length + (p.stages.map fun s => s.gates.length).sum + 2 * p.totalQueries
    omega
  · simpa [conjugateResponseHadamards, schedule, base, mapLibLeft, Function.comp_def] using hsc

end PhaseBitEquivalence

section PlanToGate

private theorem state_sum_apply {B : Type} [Fintype B] {ι : Type}
    (s : Finset ι) (f : ι → EuclideanSpace ℂ B) (b : B) :
    (∑ i ∈ s, f i) b = ∑ i ∈ s, f i b := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (f a b + ·) ih

/-- Embed a single finite basis injection `e : B ↪ Bits w` as a linear isometry
`EuclideanSpace ℂ B →ₗᵢ[ℂ] State w`. -/
private noncomputable def injIsometry {B : Type} [Fintype B] {w : Nat} (e : B ↪ Bits w) :
    EuclideanSpace ℂ B →ₗᵢ[ℂ] State w where
  toFun x := ∑ b : B, x b • EuclideanSpace.single (e b) 1
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]
  norm_map' x := by
    have hcoeff : ∀ (u : Bits w),
        (∑ b : B, x b • EuclideanSpace.single (𝕜 := ℂ) (e b) 1) u =
          if h : ∃ b : B, e b = u then x h.choose else 0 := by
      intro u
      rw [state_sum_apply]
      by_cases h : ∃ b : B, e b = u
      · rw [dite_eq_left h, Finset.sum_eq_single h.choose]
        · simp [EuclideanSpace.single, h.choose_spec]
        · intro b _ hb
          have hne : u ≠ e b := fun he => hb (e.injective (he.symm.trans h.choose_spec.symm))
          simp [EuclideanSpace.single, hne]
        · intro ha; exact (ha (Finset.mem_univ _)).elim
      · rw [dite_eq_right h, Finset.sum_eq_zero]
        intro b _
        have hne : u ≠ e b := fun he => h ⟨b, he.symm⟩
        simp [EuclideanSpace.single, hne]
    have hsq : ‖∑ b : B, x b • EuclideanSpace.single (𝕜 := ℂ) (e b) 1‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      classical
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
      · rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
        apply Finset.sum_congr rfl; intro b _
        rw [hcoeff (e b), dite_eq_left ⟨b, rfl⟩, e.injective (Exists.choose_spec (⟨b, rfl⟩ : ∃ c, e c = e b))]
      · intro u _ hu
        rw [hcoeff u, dite_eq_right (by rintro ⟨b, rfl⟩; exact hu (Finset.mem_image_of_mem e (Finset.mem_univ b)))]
        simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Extend a linear isometry on `B` between two embeddings `e₁ e₂ : B ↪ Bits w`
to a global linear isometry on `State w`. -/
private theorem exists_unitary_intertwining {B : Type} [Fintype B] {w : Nat}
    (U : EuclideanSpace ℂ B →ₗᵢ[ℂ] State w) (V : EuclideanSpace ℂ B →ₗᵢ[ℂ] State w) :
    ∃ W : State w →ₗᵢ[ℂ] State w, ∀ x : EuclideanSpace ℂ B, W (U x) = V x := by
  classical
  have hgram : Matrix.gram ℂ (fun b : B => U (EuclideanSpace.single b 1)) =
      Matrix.gram ℂ (fun b : B => V (EuclideanSpace.single b 1)) := by
    ext i j
    simp only [Matrix.gram_apply, U.inner_map_map, V.inner_map_map]
  obtain ⟨W, hW⟩ := exists_isometry_of_equal_gram _ _ hgram
  refine ⟨W, fun x => ?_⟩
  have hx : x = ∑ b : B, x b • EuclideanSpace.single b 1 := by
    apply PiLp.ext; intro b
    rw [state_sum_apply, Finset.sum_eq_single b]
    · simp [EuclideanSpace.single]
    · intro c _ hc; simp [EuclideanSpace.single, hc.symm]
    · intro ha; exact (ha (Finset.mem_univ _)).elim
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp only [map_sum, map_smul, hW]

/-- Every abstract `QuantumQuery.Plan` with linear isometric post-processing compiles
exactly into a `GateQueryProgram allUnitaryLib` using `r + 1` gates, exact schedule,
and `max w_B (W * d + W + w_work) + 1` wires. -/
theorem gateQueryProgram_of_plan {Addr B : Type} [Fintype B] [Nonempty Addr]
    {width : Nat → Nat} {r : Nat} (P : Plan Addr B width)
    (post : Nat → (EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B))
    (hpost : ∀ t < r, ∀ x, post t x = P.post t x) :
    ∃ (wires : Nat) (prog : GateQueryProgram allUnitaryLib Addr wires),
      prog.rounds = r ∧ (∀ t < r, prog.widthAt t = width t) ∧
      prog.gateCount = r + 1 ∧
      ∀ f : Addr → Bool, ∀ goal : Bool,
        prog.successProb f goal = eventProbability (fun b => P.output b = goal) (P.state r f) := by
  classical
  have hBne : Nonempty B := by
    by_contra! he; have hz : ‖P.initial‖ ^ 2 = 0 := by simp [EuclideanSpace.norm_sq_eq]
    rw [P.initial_unit] at hz; norm_num at hz
  obtain ⟨b₀⟩ := hBne
  obtain ⟨a₀⟩ := ‹Nonempty Addr›
  let W := (List.ofFn fun t : Fin r => width t.val).foldr max 0
  have hW : ∀ t : Fin r, width t.val ≤ W := by
    intro t
    dsimp only [W]
    have hmem : width t.val ∈ List.ofFn fun t : Fin r => width t.val := List.mem_ofFn.mpr ⟨t, rfl⟩
    generalize List.ofFn (fun t : Fin r => width t.val) = xs at hmem ⊢
    induction xs with
    | nil => cases hmem
    | cons x rest ih => rcases List.mem_cons.mp hmem with rfl | h' <;>
        [exact le_max_left _ _; exact (ih h').trans (le_max_right _ _)]
  have hcardB : Fintype.card B ≤ 2 ^ Fintype.card B := Nat.lt_two_pow_self.le
  let d := Fintype.card B
  let wBase := max d (W * d + W + d)
  let wires := wBase + 1
  have mkBitsEmb : ∀ {X : Type} (fX : X ↪ B) (k : Nat), d ≤ k → X ↪ Bits k := by
    intro X fX k hk
    exact (fX.trans (Fintype.equivFin B).toEmbedding).trans
      ⟨fun i => binaryTranscript k i.val, fun i j h => by
        have hv := congrArg binaryValue h
        rw [binaryValue_encode, binaryValue_encode] at hv
        have hi : i.val < 2 ^ k := i.isLt.trans_le (Nat.le_trans hcardB (Nat.pow_le_pow_right (by decide) hk))
        have hj : j.val < 2 ^ k := j.isLt.trans_le (Nat.le_trans hcardB (Nat.pow_le_pow_right (by decide) hk))
        rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; exact Fin.ext hv⟩
  let embB : B ↪ Bits wBase := mkBitsEmb (Function.Embedding.refl B) wBase (le_max_left _ _)
  let embOut : B ↪ Bits wires :=
    ⟨fun b => fun i => if hi : i.val < wBase then embB b ⟨i.val, hi⟩ else P.output b,
     fun b₁ b₂ h => embB.injective (funext fun j => by
       have := congrFun h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩; simpa [j.isLt] using this)⟩
  let outWire : Fin wires := ⟨wBase, Nat.lt_succ_self wBase⟩
  let mkGate (U : State wires →ₗᵢ[ℂ] State wires) : Call allUnitaryLib wires :=
    ⟨⟨wires, U⟩, Equiv.refl _, le_rfl⟩
  have hmkGate (U : State wires →ₗᵢ[ℂ] State wires) (x : State wires) : (mkGate U).eval x = U x := by
    apply PiLp.ext; intro b
    have h := Call.eval_coordinate (mkGate U) x (wireLayout le_rfl (Equiv.refl _) b).1
      (wireLayout le_rfl (Equiv.refl _) b).2
    change (mkGate U).eval x ((wireLayout (le_rfl : wires ≤ wires) (Equiv.refl _)).symm
      (wireLayout (le_rfl : wires ≤ wires) (Equiv.refl _) b)) = _ at h
    rw [Equiv.symm_apply_apply] at h
    have h1 : (wireLayout (le_rfl : wires ≤ wires) (Equiv.refl _) b).1 = b := funext fun _ => rfl
    have h2 : slice (basisRelabel (wireLayout (le_rfl : wires ≤ wires) (Equiv.refl _)) x)
        (wireLayout (le_rfl : wires ≤ wires) (Equiv.refl _) b).2 = x := by
      apply PiLp.ext; intro u; change x _ = x u; apply congrArg x; funext i
      exact wireLayout_symm_of_lt (le_rfl : wires ≤ wires) (Equiv.refl _) u _ i
    dsimp only [mkGate, allUnitaryLib, Call.coordinates] at h
    rw [h1, h2] at h; exact h
  have mkStage (t : Fin r) :
      ∃ (l : Layout wires) (dec : Bits l.addressBits → Addr) (emb : B ↪ Bits wires),
        l.width = width t.val ∧
        ∀ (f : Addr → Bool) (x : EuclideanSpace ℂ B),
          basisRelabel l.basis.symm
            (basisPermutation (batchPermutation (f ∘ dec)) (basisRelabel l.basis (injIsometry emb x))) =
          injIsometry emb ((P.batch t.val).bitState f x) := by
    let bt := P.batch t.val
    let k := width t.val
    have hk : k ≤ W := hW t
    have hfit : k * d + k ≤ wires := by
      have : k * d ≤ W * d := Nat.mul_le_mul_right d hk
      have := le_max_right d (W * d + W + d)
      dsimp [wires, wBase]; omega
    let l : Layout wires := ⟨k, d, hfit, Equiv.refl _⟩
    have hwork_emb : bt.Work ↪ Bits (wires - (k * d + k)) :=
      mkBitsEmb ⟨fun wk => bt.layout.symm ((bt.layout b₀).1, (bt.layout b₀).2.1, wk),
        fun u v h => by simpa using congrArg (fun b => (bt.layout b).2.2) h⟩
        (wires - (k * d + k)) (by
          have : k * d ≤ W * d := Nat.mul_le_mul_right d hk
          have := le_max_right d (W * d + W + d); dsimp [wires, wBase]; omega)
    by_cases hpos : 0 < k
    · let eL : bt.Label ↪ Bits d :=
        mkBitsEmb ⟨fun u => bt.layout.symm (fun _ => u, (bt.layout b₀).2),
          fun u v h => by simpa using congrArg (fun b => (bt.layout b).1 ⟨0, hpos⟩) h⟩ d le_rfl
      let dec : Bits d → Addr := fun bits =>
        if h : ∃ u, eL u = bits then bt.key h.choose else a₀
      have hdec (u : bt.Label) : dec (eL u) = bt.key u := by
        simp only [dec, dite_eq_left (⟨u, rfl⟩ : ∃ v, eL v = eL u)]
        exact congrArg bt.key (eL.injective (Exists.choose_spec (⟨u, rfl⟩ : ∃ v, eL v = eL u)))
      let batchEmb : BatchBasis bt.Label bt.Work k ↪ BatchBasis (Bits d) (Bits (wires - (k * d + k))) k :=
        ⟨fun triple => (fun i => eL (triple.1 i), triple.2.1, hwork_emb triple.2.2),
         fun t₁ t₂ h => by
           rcases Prod.mk.inj h with ⟨h1, h23⟩; rcases Prod.mk.inj h23 with ⟨h2, h3⟩
           exact Prod.ext (funext fun i => eL.injective (congrFun h1 i))
             (Prod.ext h2 (hwork_emb.injective h3))⟩
      let emb : B ↪ Bits wires := bt.layout.toEmbedding.trans (batchEmb.trans l.basis.symm.toEmbedding)
      refine ⟨l, dec, emb, rfl, fun f x => ?_⟩
      have hsingle (b : B) :
          basisRelabel l.basis.symm (basisPermutation (batchPermutation (f ∘ dec))
            (basisRelabel l.basis (EuclideanSpace.single (emb b) 1))) =
          EuclideanSpace.single (emb (bt.layout.symm (batchFlip (f ∘ bt.key) (bt.layout b)))) 1 := by
        apply PiLp.ext; intro u
        change (EuclideanSpace.single (𝕜 := ℂ) (emb b) 1)
          (l.basis.symm (batchFlip (f ∘ dec) (l.basis u))) = _
        have hflip_eq : batchFlip (f ∘ dec) (batchEmb (bt.layout b)) =
            batchEmb (batchFlip (f ∘ bt.key) (bt.layout b)) := by
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · funext i
              change Bool.xor ((bt.layout b).2.1 i) (f (dec (eL ((bt.layout b).1 i)))) =
                Bool.xor ((bt.layout b).2.1 i) (f (bt.key ((bt.layout b).1 i)))
              rw [hdec]
            · rfl
        have hiff : l.basis.symm (batchFlip (f ∘ dec) (l.basis u)) = emb b ↔
            u = emb (bt.layout.symm (batchFlip (f ∘ bt.key) (bt.layout b))) := by
          simp only [emb, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
          constructor <;> intro h
          · have h1 := congrArg l.basis h; simp only [Equiv.apply_symm_apply] at h1
            have h2 := congrArg (batchFlip (f ∘ dec)) h1
            rw [batchFlip_involutive, hflip_eq] at h2
            exact l.basis.injective (by simpa using h2)
          · subst h; rw [Equiv.apply_symm_apply, ← hflip_eq, batchFlip_involutive]
        simp only [EuclideanSpace.single, PiLp.single_apply]
        by_cases hu : u = emb (bt.layout.symm (batchFlip (f ∘ bt.key) (bt.layout b)))
        · rw [ite_eq_left hu, ite_eq_left (hiff.mpr hu)]
        · rw [ite_eq_right hu, ite_eq_right (fun h => hu (hiff.mp h))]
      have hlin : ∀ (s : Finset B) (c : B → ℂ),
          basisRelabel l.basis.symm (basisPermutation (batchPermutation (f ∘ dec))
            (basisRelabel l.basis (∑ b ∈ s, c b • EuclideanSpace.single (emb b) 1))) =
          ∑ b ∈ s, c b • EuclideanSpace.single (emb (bt.layout.symm (batchFlip (f ∘ bt.key) (bt.layout b)))) 1 := by
        intro s c
        apply PiLp.ext; intro u
        have hsum : ∀ (v : Bits wires), (∑ b ∈ s, c b • EuclideanSpace.single (𝕜 := ℂ) (emb b) 1) v =
            ∑ b ∈ s, (c b • EuclideanSpace.single (𝕜 := ℂ) (emb b) 1) v := by
          intro v; rw [state_sum_apply]
        change (∑ b ∈ s, c b • EuclideanSpace.single (𝕜 := ℂ) (emb b) 1) _ =
          (∑ b ∈ s, c b • EuclideanSpace.single (𝕜 := ℂ) _ 1) u
        rw [state_sum_apply, state_sum_apply]
        apply Finset.sum_congr rfl; intro b _
        have hs := congrArg (fun z : State wires => z u) (hsingle b)
        change c b * _ = c b * _; exact congrArg (c b * ·) hs
      change basisRelabel l.basis.symm (basisPermutation (batchPermutation (f ∘ dec))
        (basisRelabel l.basis (∑ b : B, x b • EuclideanSpace.single (emb b) 1))) = _
      rw [hlin]
      let π : Equiv.Perm B := bt.layout.trans ((batchPermutation (f ∘ bt.key)).trans bt.layout.symm)
      have hsum_pi := Equiv.sum_comp π (fun b : B => (bt.bitState f x) b • EuclideanSpace.single (𝕜 := ℂ) (emb b) 1)
      change _ = ∑ b : B, (bt.bitState f x) b • EuclideanSpace.single (𝕜 := ℂ) (emb b) 1
      rw [← hsum_pi]
      apply Finset.sum_congr rfl; intro b _
      have hπ : π b = bt.layout.symm (batchFlip (f ∘ bt.key) (bt.layout b)) := rfl
      have hxπ : bt.bitState f x (π b) = x b := by
        change x (π.symm (π b)) = x b; rw [Equiv.symm_apply_apply]
      rw [hxπ, hπ]
    · have hk0 : k = 0 := by omega
      let emb : B ↪ Bits wires :=
        ⟨fun b => padBits (embB b), fun b₁ b₂ h => embB.injective (by
          simpa using congrArg (restrictBits (Nat.le_succ wBase)) h)⟩
      refine ⟨l, fun _ => a₀, emb, rfl, fun f x => ?_⟩
      have hl0 : ∀ (y : State wires), basisRelabel l.basis.symm
          (basisPermutation (batchPermutation (f ∘ fun _ : Bits l.addressBits => a₀))
            (basisRelabel l.basis y)) = y := by
        intro y; apply PiLp.ext; intro u
        have hp : batchFlip (Work := Bits (wires - (k * d + k))) (k := k) (f ∘ fun _ : Bits d => a₀)
            (l.basis u) = l.basis u := by
          refine Prod.ext rfl (Prod.ext (funext fun i => (by have := i.isLt; omega : False).elim) rfl)
        change y (l.basis.symm (batchFlip _ (l.basis u))) = y u
        rw [hp, Equiv.symm_apply_apply]
      have hb0 : bt.bitState f x = x := by
        apply PiLp.ext; intro b
        have hp : batchFlip (Work := bt.Work) (k := k) (f ∘ bt.key) (bt.layout b) = bt.layout b :=
          Prod.ext rfl (Prod.ext (funext fun i => (by have := i.isLt; omega : False).elim) rfl)
        change x (bt.layout.symm (batchFlip _ (bt.layout b))) = x b
        rw [hp, Equiv.symm_apply_apply]
      rw [hl0, hb0]
  choose stLayout stDec stEmb stWidth stSpec using mkStage
  let frame (t : Nat) : B ↪ Bits wires := if ht : t < r then stEmb ⟨t, ht⟩ else embOut
  let frameIso (t : Nat) : EuclideanSpace ℂ B →ₗᵢ[ℂ] State wires := injIsometry (frame t)
  have hprep_ex : ∃ U : State wires →ₗᵢ[ℂ] State wires,
      U (EuclideanSpace.single (fun _ : Fin wires => false) 1) = frameIso 0 P.initial := by
    let x₀ : Fin 1 → State wires := fun _ => EuclideanSpace.single (fun _ => false) 1
    let y₀ : Fin 1 → State wires := fun _ => frameIso 0 P.initial
    have hg : Matrix.gram ℂ x₀ = Matrix.gram ℂ y₀ := by
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.gram_apply, x₀, y₀, inner_self_eq_norm_sq_to_K, LinearIsometry.norm_map,
        P.initial_unit, EuclideanSpace.single, PiLp.norm_single, norm_one]
    obtain ⟨U, hU⟩ := exists_isometry_of_equal_gram x₀ y₀ hg
    exact ⟨U, hU 0⟩
  obtain ⟨Uprep, hUprep⟩ := hprep_ex
  have hstep_ex (t : Fin r) : ∃ U : State wires →ₗᵢ[ℂ] State wires,
      ∀ x : EuclideanSpace ℂ B, U (frameIso t.val x) = frameIso (t.val + 1) (post t.val x) :=
    exists_unitary_intertwining (frameIso t.val) ((frameIso (t.val + 1)).comp (post t.val))
  choose Ustep hUstep using hstep_ex
  let stages : List (GateStage allUnitaryLib Addr wires) :=
    List.ofFn fun t : Fin r => ⟨stLayout t, stDec t, [mkGate (Ustep t)]⟩
  let prog : GateQueryProgram allUnitaryLib Addr wires :=
    ⟨fun _ => false, [mkGate Uprep], stages, some outWire⟩
  have hrun (f : Addr → Bool) : ∀ (k : Nat), k ≤ r →
      runStages (stages.take k) f prog.start = frameIso k (P.state k f) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.take_zero, runStages, List.foldl_nil, prog, GateQueryProgram.start,
        eval_cons, eval_nil, hmkGate, hUprep, Plan.state, runPrefix]
    | succ k ih =>
      have hlt : k < r := hk
      have hlen : k < stages.length := by simp [stages, hlt]
      rw [List.take_succ_eq_append_getElem hlen]
      simp only [runStages, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
      rw [ih hlt.le]
      have hget : stages[k]'hlen = ⟨stLayout ⟨k, hlt⟩, stDec ⟨k, hlt⟩, [mkGate (Ustep ⟨k, hlt⟩)]⟩ := by
        simp [stages]
      rw [hget]
      simp only [GateStage.applyOracle, eval_cons, eval_nil, hmkGate]
      have hfk : frameIso k = injIsometry (stEmb ⟨k, hlt⟩) := by simp [frameIso, frame, hlt]
      rw [hfk, stSpec ⟨k, hlt⟩ f (P.state k f), ← hfk, hUstep ⟨k, hlt⟩, hpost k hlt]
      rfl
  refine ⟨wires, prog, by simp [prog, GateQueryProgram.rounds, stages], fun t ht => ?_, ?_, fun f goal => ?_⟩
  · simp [prog, GateQueryProgram.widthAt, stages, ht, stWidth]
  · simp [prog, GateQueryProgram.gateCount, stages, List.map_ofFn, Function.comp_def, Nat.add_comm]
  · unfold GateQueryProgram.successProb GateQueryProgram.state
    have hfin := hrun f r le_rfl
    rw [show stages.take r = stages from List.take_of_length_le (by simp [stages])] at hfin
    rw [hfin]
    have hfr : frameIso r = injIsometry embOut := by simp [frameIso, frame]
    rw [hfr]
    set x := P.state r f
    have hcoeff : ∀ (u : Bits wires), injIsometry embOut x u =
        if h : ∃ b : B, embOut b = u then x h.choose else 0 := by
      intro u; change (∑ b : B, x b • EuclideanSpace.single (𝕜 := ℂ) (embOut b) 1) u = _
      rw [state_sum_apply]
      by_cases h : ∃ b : B, embOut b = u
      · rw [dite_eq_left h, Finset.sum_eq_single h.choose]
        · simp [EuclideanSpace.single, h.choose_spec]
        · intro b _ hb
          have hne : u ≠ embOut b := fun he => hb (embOut.injective (he.symm.trans h.choose_spec.symm))
          simp [EuclideanSpace.single, hne]
        · intro ha; exact (ha (Finset.mem_univ _)).elim
      · rw [dite_eq_right h, Finset.sum_eq_zero]
        intro b _
        have hne : u ≠ embOut b := fun he => h ⟨b, he.symm⟩
        simp [EuclideanSpace.single, hne]
    unfold eventProbability
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embOut))]
    · rw [Finset.sum_image (fun a _ b _ h => embOut.injective h)]
      apply Finset.sum_congr rfl; intro b _
      have hex : ∃ c : B, embOut c = embOut b := ⟨b, rfl⟩
      rw [hcoeff (embOut b), dite_eq_left hex, embOut.injective hex.choose_spec]
      have hread : prog.read (embOut b) = P.output b := by
        change (if hi : wBase < wBase then embB b ⟨wBase, hi⟩ else P.output b) = P.output b
        exact dite_eq_right (lt_irrefl wBase)
      simp [hread]
    · intro u _ hu
      rw [hcoeff u, dite_eq_right (by rintro ⟨b, rfl⟩; exact hu (Finset.mem_image_of_mem embOut (Finset.mem_univ b)))]
      simp

/-- Exact equivalence between `LinearBitAchieves` and `GateAchieves allUnitaryLib`. -/
theorem linearBitAchieves_iff_gateAchieves (a : Nat) (width : Nat → Nat) (r : Nat) (rate : ℝ) :
    LinearBitAchieves a width r rate ↔
      GateAchieves allUnitaryLib (thresholdAnswer (a := a)) parityLabel width r rate := by
  refine ⟨?_, linearBitAchieves_of_gateAchieves⟩
  rintro ⟨B, fB, P, ⟨post, hpost⟩, hs⟩
  let _ : Fintype B := fB
  obtain ⟨wires, prog, hr, hw, _, hp⟩ := gateQueryProgram_of_plan P post hpost
  exact ⟨wires, prog, hr, fun t ht => by simpa [stoppedWidth, ht] using hw t ht,
    fun i => (hp (thresholdAnswer i) (parityLabel i)).symm ▸ hs i⟩

end PlanToGate

section UQ1ToUQ7

/-! ### UQ1: Gate-level monotone-query equivalence -/

/-- UQ1 (forward, SignedDAG): any `GateQueryProgram` over any library `lib` querying monotone
predicates on a signed DAG `G` of rank `a` compiles to a `GateQueryProgram` for `OP_a` with
`0` extra queries, `0` extra rounds, `0` extra gates (plus at most `1` `X` gate if `g 0 = true`),
and identical wire count (or `+ 1` wire when flipping output). -/
theorem uq1_signedDAG_to_ordered {G : Type} {lib : Library G} {n a wires : Nat}
    (D : SignedDAG n) (g : Transcript n → Bool) (hA : IsRank D g (topSystem n) a)
    (p : GateQueryProgram lib (MonotoneQuestion D) wires) :
    ∃ (key : MonotoneQuestion D → Fin (a + 2)) (states : Fin (a + 1) → CompatibleSystem D),
      let q := p.rekey key
      q.totalWires = p.totalWires ∧ q.workspaceWires = p.workspaceWires ∧
      q.gateCount = p.gateCount ∧ q.rounds = p.rounds ∧
      q.schedule = p.schedule ∧ q.totalQueries = p.totalQueries ∧
      ∀ i : Fin (a + 1),
        q.successProb (thresholdAnswer i) (Bool.xor (g (zeroTranscript n)) (parityLabel i)) =
          p.successProb (fun mq => mq.val (states i)) (g (run (states i).table)) := by
  classical
  obtain ⟨states, _, hranks, hcuts, hlabel⟩ := ordered_rank_query_maps D g hA
  let key (mq : MonotoneQuestion D) : Fin (a + 2) :=
    ⟨Classical.choose (hcuts mq.val mq.property),
      Nat.lt_succ_of_le (Classical.choose_spec (hcuts mq.val mq.property)).1⟩
  refine ⟨key, states, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := p.rekey_resources key
  refine ⟨h1, h2, h3, h4, h5, h6, fun i => ?_⟩
  unfold GateQueryProgram.successProb GateQueryProgram.read
  rw [p.rekey_state key]
  have hf : thresholdAnswer i ∘ key = fun mq => mq.val (states i) :=
    funext fun mq => ((Classical.choose_spec (hcuts mq.val mq.property)).2 i).symm
  have hl : g (run (states i).table) = Bool.xor (g (zeroTranscript n)) (parityLabel i) := by
    rw [(hlabel (states i)).2, hranks]; rfl
  rw [hf, hl]; rfl

/-- UQ1 (backward, SignedDAG): any `GateQueryProgram` for `OP_a` compiles to a monotone-predicate
`GateQueryProgram` on `D` using rank-threshold addresses with `0` extra queries, rounds, gates,
and identical wires. -/
theorem uq1_ordered_to_signedDAG {G : Type} {lib : Library G} {n a wires : Nat}
    (D : SignedDAG n) (g : Transcript n → Bool) (hA : IsRank D g (topSystem n) a)
    (p : GateQueryProgram lib (Fin (a + 2)) wires) :
    ∃ key : Fin (a + 2) → MonotoneQuestion D,
      let q := p.rekey key
      q.totalWires = p.totalWires ∧ q.workspaceWires = p.workspaceWires ∧
      q.gateCount = p.gateCount ∧ q.rounds = p.rounds ∧
      q.schedule = p.schedule ∧ q.totalQueries = p.totalQueries ∧
      ∀ s : CompatibleSystem D,
        q.successProb (fun mq => mq.val s) (Bool.xor (g (zeroTranscript n)) (g (run s.table))) =
          p.successProb (thresholdAnswer ⟨canonicalRank g s, by
            have := (ordered_rank_query_maps D g hA).choose_spec.2.2.2 s
            exact Nat.lt_succ_of_le this.1⟩)
            (parityLabel ⟨canonicalRank g s, by
              have := (ordered_rank_query_maps D g hA).choose_spec.2.2.2 s
              exact Nat.lt_succ_of_le this.1⟩) := by
  classical
  have hmaps := ordered_rank_query_maps D g hA
  let key (cut : Fin (a + 2)) : MonotoneQuestion D :=
    ⟨systemThreshold g cut.val, systemThreshold_monotone g cut.val⟩
  refine ⟨key, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := p.rekey_resources key
  refine ⟨h1, h2, h3, h4, h5, h6, fun s => ?_⟩
  unfold GateQueryProgram.successProb GateQueryProgram.read
  rw [p.rekey_state key]
  have hl := (hmaps.choose_spec.2.2.2 s).2
  have hxor : Bool.xor (g (zeroTranscript n)) (g (run s.table)) =
      (canonicalRank g s % 2 == 1) := by
    rw [hl]; cases g (zeroTranscript n) <;> cases (canonicalRank g s % 2 == 1) <;> rfl
  rw [hxor]; rfl

/-- UQ1 (poset forward): any `GateQueryProgram` over any `lib` querying monotone predicates on a
finite poset `P` with bottom compiles to `OP_A` (`A = posetAlternationDegree g`) with `0` extra
queries, rounds, gates, and identical wires. -/
theorem uq1_poset_to_ordered {G P : Type} [PartialOrder P] [OrderBot P] [Fintype P]
    {lib : Library G} {wires : Nat} (g : P → Bool)
    (p : GateQueryProgram lib (PosetMonotoneQuestion P) wires) :
    ∃ (key : PosetMonotoneQuestion P → Fin (posetAlternationDegree g + 2))
      (states : Fin (posetAlternationDegree g + 1) → P),
      let q := p.rekey key
      q.totalWires = p.totalWires ∧ q.workspaceWires = p.workspaceWires ∧
      q.gateCount = p.gateCount ∧ q.rounds = p.rounds ∧
      q.schedule = p.schedule ∧ q.totalQueries = p.totalQueries ∧
      ∀ i, q.successProb (thresholdAnswer i) (Bool.xor (g ⊥) (parityLabel i)) =
        p.successProb (fun mq => mq.val (states i)) (g (states i)) := by
  classical
  obtain ⟨states, _, hm, hlabel⟩ := poset_maximal_alternating_chain g
  have hcuts (mq : PosetMonotoneQuestion P) :
      ∃ cut ≤ posetAlternationDegree g + 1, ∀ i, mq.val (states i) = decide (cut ≤ i.val) :=
    monotone_chain_cut (fun i => mq.val (states i)) (fun _ _ hij => mq.property (hm.monotone hij))
  let key (mq : PosetMonotoneQuestion P) : Fin (posetAlternationDegree g + 2) :=
    ⟨(hcuts mq).choose, Nat.lt_succ_of_le (hcuts mq).choose_spec.1⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := p.rekey_resources key
  refine ⟨key, states, h1, h2, h3, h4, h5, h6, fun i => ?_⟩
  unfold GateQueryProgram.successProb GateQueryProgram.read
  rw [p.rekey_state key]
  have hf : thresholdAnswer i ∘ key = fun mq => mq.val (states i) :=
    funext fun mq => ((hcuts mq).choose_spec.2 i).symm
  rw [hf, hlabel i]; rfl

/-- UQ1 (poset backward): any `GateQueryProgram` for `OP_A` (`A = posetAlternationDegree g`)
compiles to a monotone-predicate `GateQueryProgram` on `P` with `0` extra queries, rounds, gates,
and identical wires. -/
theorem uq1_ordered_to_poset {G P : Type} [PartialOrder P] [OrderBot P] [Fintype P]
    {lib : Library G} {wires : Nat} (g : P → Bool)
    (p : GateQueryProgram lib (Fin (posetAlternationDegree g + 2)) wires) :
    ∃ key : Fin (posetAlternationDegree g + 2) → PosetMonotoneQuestion P,
      let q := p.rekey key
      q.totalWires = p.totalWires ∧ q.workspaceWires = p.workspaceWires ∧
      q.gateCount = p.gateCount ∧ q.rounds = p.rounds ∧
      q.schedule = p.schedule ∧ q.totalQueries = p.totalQueries ∧
      ∀ s : P, q.successProb (fun mq => mq.val s) (Bool.xor (g ⊥) (g s)) =
        p.successProb (thresholdAnswer ⟨posetAlternationRank g s, Nat.lt_succ_of_le (poset_rank_le_degree g s)⟩)
          (parityLabel ⟨posetAlternationRank g s, Nat.lt_succ_of_le (poset_rank_le_degree g s)⟩) := by
  let key (cut : Fin (posetAlternationDegree g + 2)) : PosetMonotoneQuestion P :=
    ⟨fun s => decide (cut.val ≤ posetAlternationRank g s),
      fun _ _ hxy hx => decide_eq_true ((of_decide_eq_true hx).trans (poset_rank_mono g hxy))⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := p.rekey_resources key
  refine ⟨key, h1, h2, h3, h4, h5, h6, fun s => ?_⟩
  unfold GateQueryProgram.successProb GateQueryProgram.read
  rw [p.rekey_state key]
  have hp := poset_rank_parity g s
  have hxor : Bool.xor (g ⊥) (g s) = (posetAlternationRank g s % 2 == 1) := by
    rw [hp]; cases g ⊥ <;> cases (posetAlternationRank g s % 2 == 1) <;> rfl
  rw [hxor]; rfl

/-- UQ1 (exact `LinearBitAchieves` upper bound for any poset gate program, accounting for `g ⊥`). -/
theorem uq1_poset_gate_le_ordered {G P : Type} [PartialOrder P] [OrderBot P] [Fintype P]
    {lib : Library G} {wires : Nat} (g : P → Bool)
    (p : GateQueryProgram lib (PosetMonotoneQuestion P) wires) (rate : ℝ)
    (hs : ∀ s : P, rate ≤ p.successProb (fun mq => mq.val s) (g s)) :
    LinearBitAchieves (posetAlternationDegree g) p.widthAt p.rounds rate := by
  obtain ⟨key, states, _, _, _, hr, hsc, _, hprob⟩ := uq1_poset_to_ordered g p
  have hw_eq : ∀ t < p.rounds, (p.rekey key).widthAt t = p.widthAt t := fun t _ => by
    simp [GateQueryProgram.widthAt, GateQueryProgram.rekey, Function.comp_def]
  cases hb : g ⊥
  · have hlin := linearBitAchieves_of_program (p.rekey key) rate fun i => by
      have := hprob i; rw [hb, Bool.false_xor] at this; exact (hs (states i)).trans this.symm.le
    rw [hr] at hlin
    exact gram_sdp_iff_linear_bit.mp ((gram_sdp_schedule_congr hw_eq).mp (gram_sdp_iff_linear_bit.mpr hlin))
  · have hlin := linearBitAchieves_of_program (p.rekey key).flipOutput rate fun i => by
      obtain ⟨hsp, _, _, _⟩ := (p.rekey key).flipOutput_spec (thresholdAnswer i) (!(parityLabel i))
      rw [Bool.not_not] at hsp
      have := hprob i; rw [hb, Bool.true_xor] at this
      exact (hs (states i)).trans (this.symm.trans hsp.symm).le
    have hfr : (p.rekey key).flipOutput.rounds = p.rounds :=
      ((p.rekey key).flipOutput_spec (thresholdAnswer 0) false).2.2.2.trans hr
    have hfsc : (p.rekey key).flipOutput.schedule = p.schedule :=
      ((p.rekey key).flipOutput_spec (thresholdAnswer 0) false).2.2.1.trans hsc
    have hfw : ∀ t < p.rounds, (p.rekey key).flipOutput.widthAt t = p.widthAt t := fun t ht => by
      have h1 : t < (p.rekey key).flipOutput.stages.length := by
        change t < (p.rekey key).flipOutput.rounds; omega
      have h2 : t < p.stages.length := ht
      simp only [GateQueryProgram.widthAt, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
        Option.map_some, Option.getD_some]
      have hg := congrArg (fun l => l[t]?) hfsc
      simp only [GateQueryProgram.schedule, List.getElem?_map, List.getElem?_eq_getElem h1,
        List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] at hg
      exact hg
    rw [hfr] at hlin
    exact gram_sdp_iff_linear_bit.mp ((gram_sdp_schedule_congr hfw).mp (gram_sdp_iff_linear_bit.mpr hlin))

/-- UQ1 (reversible address remapping gadget): any finite address remapping `f : Bits k → Bits m`
is implemented reversibly (and uncomputed cleanly) in `elementaryLib` using `lookupGates` with
at most `m * 2^k * (4k + 1)` gates and `k` clean ancillas. -/
theorem uq1_reversible_address_remap_gadget {n k m : Nat} (inp : Fin k → Fin n)
    (out : Fin m → Fin n) (anc : List (Fin n)) (f : Bits k → Bits m)
    (hinj : Function.Injective inp) (hout : Function.Injective out)
    (hio : ∀ i j, inp i ≠ out j) (hand : anc.Nodup) (hoa : ∀ j, out j ∉ anc)
    (hia : ∀ i, inp i ∉ anc) (hlen : k ≤ anc.length + 2) :
    (lookupGates inp out anc f).length ≤ m * (2 ^ k * (4 * k + 1)) ∧
    UsesOnlyClassical (lookupGates inp out anc f) ∧
    (∀ ψ : State n, eval (lookupGates inp out anc f).reverse (eval (lookupGates inp out anc f) ψ) = ψ) ∧
    ActsAs (lookupGates inp out anc f) (CleanAnc anc)
      (fun b w => if h : ∃ j : Fin m, out j = w then Bool.xor (b w) (f (b ∘ inp) h.choose) else b w) := by
  obtain ⟨h1, h2, h3⟩ := lookupGates_spec inp out anc f hinj hout hio hand hoa hia hlen
  exact ⟨h2, h3, elementary_eval_reverse _, h1⟩

/-! ### UQ2: Single-batch spectral optimum -/

theorem uq2_gate_single_batch_upper {G : Type} {lib : Library G} {a m wires : Nat} {rate : ℝ}
    (ha : 0 < a) (p : GateQueryProgram lib (Fin (a + 2)) wires)
    (hr : p.rounds = 1) (hm : p.widthAt 0 = m)
    (hs : ∀ i : Fin (a + 1), rate ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    ∃ w : LegalWord (retainedRank a) m → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
      rate ≤ spectrumParityScore (mixedSpectrum w) := by
  have hlin := linearBitAchieves_of_gateAchieves (width := fun _ => m) ⟨wires, p, hr, fun t ht => by
    have : t = 0 := by omega
    subst this; exact hm, hs⟩
  exact (linear_bit_achieves_iff_spectrum ha).mp hlin

theorem uq2_allUnitary_iff_spectrum {a m : Nat} {rate : ℝ} (ha : 0 < a) :
    GateAchieves allUnitaryLib (thresholdAnswer (a := a)) parityLabel (fun _ => m) 1 rate ↔
      ∃ w : LegalWord (retainedRank a) m → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
        rate ≤ spectrumParityScore (mixedSpectrum w) :=
  (linearBitAchieves_iff_gateAchieves a (fun _ => m) 1 rate).symm.trans
    (linear_bit_achieves_iff_spectrum ha)

/-! ### UQ3: One-query exact cosecant optimum -/

theorem uq3_gate_one_query_upper {G : Type} {lib : Library G} {a wires : Nat} {rate : ℝ}
    (ha : 0 < a) (p : GateQueryProgram lib (Fin (a + 2)) wires)
    (hr : p.rounds = 1) (hm : p.widthAt 0 = 1)
    (hs : ∀ i : Fin (a + 1), rate ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    rate ≤ oneQueryCosecantScore (retainedRank a) := by
  have hlin := linearBitAchieves_of_gateAchieves (width := fun _ => 1) ⟨wires, p, hr, fun t ht => by
    have : t = 0 := by omega
    subst this; exact hm, hs⟩
  exact (linear_bit_one_query_cosecant ha).mp hlin

theorem uq3_allUnitary_iff_cosecant {a : Nat} {rate : ℝ} (ha : 0 < a) :
    GateAchieves allUnitaryLib (thresholdAnswer (a := a)) parityLabel (fun _ => 1) 1 rate ↔
      rate ≤ oneQueryCosecantScore (retainedRank a) :=
  (linearBitAchieves_iff_gateAchieves a (fun _ => 1) 1 rate).symm.trans
    (linear_bit_one_query_cosecant ha)

/-! ### UQ4: Single-batch lower bounds (bounded-error and exact) -/

theorem uq4_gate_bounded_error_lower {G : Type} {lib : Library G} {a m wires : Nat} {ε : ℝ}
    (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (p : GateQueryProgram lib (Fin (a + 2)) wires)
    (hr : p.rounds = 1) (hm : p.widthAt 0 = m)
    (hs : ∀ i : Fin (a + 1), 1 - ε ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    ((2 * ((a + 1) / 2) : Nat) : ℝ) * (1 - 2 * Real.sqrt (ε * (1 - ε))) / 2 ≤ m := by
  have h := bounded_error_ordered_bit_queries p.toPlan ε hε hhalf (fun i => by
    have := p.toPlan_state (thresholdAnswer i); rw [hr] at this; rw [this]; exact hs i)
  rwa [hm] at h

theorem uq4_gate_exact_lower {G : Type} {lib : Library G} {a m wires : Nat}
    (p : GateQueryProgram lib (Fin (a + 2)) wires)
    (hr : p.rounds = 1) (hm : p.widthAt 0 = m)
    (hs : ∀ i : Fin (a + 1), 1 ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    (a + 1) / 2 ≤ m := by
  have h := uq4_gate_bounded_error_lower (ε := 0) (by norm_num) (by norm_num) p hr hm (by simpa using hs)
  norm_num at h
  exact_mod_cast h

/-! ### UQ5: Exact Gram SDP for fixed schedule -/

theorem uq5_gate_gram_sdp_upper {G : Type} {lib : Library G} {a wires : Nat} {rate : ℝ}
    (p : GateQueryProgram lib (Fin (a + 2)) wires)
    (hs : ∀ i : Fin (a + 1), rate ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    Nonempty (FeasiblePoint a p.widthAt p.rounds rate) :=
  gram_sdp_iff_linear_bit.mpr (linearBitAchieves_of_program p rate hs)

theorem uq5_allUnitary_iff_gram_sdp (a : Nat) (width : Nat → Nat) (r : Nat) (rate : ℝ) :
    GateAchieves allUnitaryLib (thresholdAnswer (a := a)) parityLabel width r rate ↔
      Nonempty (FeasiblePoint a width r rate) :=
  (linearBitAchieves_iff_gateAchieves a width r rate).symm.trans gram_sdp_iff_linear_bit.symm

/-! ### UQ6: Fixed-round interval and total-query lower bounds -/

theorem uq6_gate_interval_lower {G : Type} {lib : Library G} {a wires : Nat} {γ : ℝ}
    (hγ : 0 < γ) (p : GateQueryProgram lib (Fin (a + 2)) wires) (hr : 0 < p.rounds)
    (hs : ∀ i : Fin (a + 1), 1 / 2 + γ ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    a + 1 < 2 * (∏ t ∈ Finset.range p.rounds, intervalParts p.rounds (p.widthAt t) γ) :=
  fixed_round_interval_lower hγ hr (p.achieves_of_program (thresholdAnswer (a := a)) parityLabel _ hs)

theorem uq6_gate_budget_lower {G : Type} {lib : Library G} {a wires : Nat} {γ : ℝ}
    (hγ : 0 < γ) (p : GateQueryProgram lib (Fin (a + 2)) wires) (hr : 0 < p.rounds)
    (hs : ∀ i : Fin (a + 1), 1 / 2 + γ ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    (p.rounds : ℝ) * ((((a : ℝ) + 1) / 2) ^ (1 / (p.rounds : ℝ)) /
      (16 * (p.rounds : ℝ) ^ 2 / γ ^ 2 + 1) - 1) < (p.totalQueries : ℝ) := by
  have h := fixed_round_budget_lower hγ hr (p.achieves_of_program (thresholdAnswer (a := a)) parityLabel _ hs)
  rwa [p.totalQueries_eq_sum, Nat.cast_sum]

theorem uq6_gate_power_lower {G : Type} {lib : Library G} {a wires : Nat} {γ : ℝ}
    (hγ : 0 < γ) (p : GateQueryProgram lib (Fin (a + 2)) wires) (hr : 0 < p.rounds)
    (hs : ∀ i : Fin (a + 1), 1 / 2 + γ ≤ p.successProb (thresholdAnswer i) (parityLabel i))
    (hsize : 2 * (2 * (16 * (p.rounds : ℝ) ^ 2 / γ ^ 2 + 1)) ^ p.rounds ≤ (a : ℝ) + 1) :
    (p.rounds : ℝ) * ((((a : ℝ) + 1) / 2) ^ (1 / (p.rounds : ℝ))) /
      (2 * (16 * (p.rounds : ℝ) ^ 2 / γ ^ 2 + 1)) < (p.totalQueries : ℝ) := by
  have h := fixed_round_power_lower hγ hr (p.achieves_of_program (thresholdAnswer (a := a)) parityLabel _ hs) hsize
  rwa [p.totalQueries_eq_sum, Nat.cast_sum]

/-! ### UQ7: Growing-round weighted adversary lower bounds -/

theorem uq7_gate_adversary_lower {G : Type} {lib : Library G} {a wires : Nat} {ε : ℝ}
    (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (p : GateQueryProgram lib (Fin (a + 2)) wires)
    (hs : ∀ i : Fin (a + 1), 1 - ε ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * initialWeight a / (2 * (Real.pi + 1)) ≤
      ∑ t ∈ Finset.range p.rounds, (Nat.clog 2 (p.widthAt t + 1) : ℝ) := by
  simpa using bit_mixture_adversary_lower (fun _ : Unit => p.toPlan) (fun _ => 1)
    (fun _ => zero_le_one) (by simp) ε hε hhalf (fun i => by
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, one_mul]
      change 1 - ε ≤ eventProbability (fun b => p.read b = parityLabel i) (p.toPlan.state p.rounds (thresholdAnswer i))
      rw [p.toPlan_state]; exact hs i)

theorem uq7_gate_round_budget_lower {G : Type} {lib : Library G} {a wires : Nat} {ε : ℝ}
    (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (p : GateQueryProgram lib (Fin (a + 2)) wires) (hr : 0 < p.rounds)
    (hs : ∀ i : Fin (a + 1), 1 - ε ≤ p.successProb (thresholdAnswer i) (parityLabel i)) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * initialWeight a / (4 * (Real.pi + 1)) ≤
      (p.rounds : ℝ) * Real.logb 2 (1 + (p.totalQueries : ℝ) / (p.rounds : ℝ)) := by
  have h := bit_mixture_round_budget_lower (fun _ : Unit => p.toPlan) hr (fun _ => 1)
    (fun _ => zero_le_one) (by simp) ε hε hhalf (fun i => by
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, one_mul]
      change 1 - ε ≤ eventProbability (fun b => p.read b = parityLabel i) (p.toPlan.state p.rounds (thresholdAnswer i))
      rw [p.toPlan_state]; exact hs i)
  rwa [p.totalQueries_eq_sum, Nat.cast_sum]

theorem uq7_gate_polynomial_round_lower {G : Type} {lib : Library G} {a q d wires : Nat} {ε : ℝ}
    (hε : 0 ≤ ε) (hhalf : ε < 1 / 2)
    (p : GateQueryProgram lib (Fin (a + 2)) wires) (hr : 0 < p.rounds)
    (hs : ∀ i : Fin (a + 1), 1 - ε ≤ p.successProb (thresholdAnswer i) (parityLabel i))
    (hq : 2 ≤ q) (hqlog : 6 ≤ (q : ℝ) * Real.log 2)
    (hsize : 2 ^ q ≤ a + 1) (hm : p.totalQueries ≤ q ^ d) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * ((q : ℝ) * Real.log 2) /
      (8 * (Real.pi + 1) * ((d : ℝ) + 1) * Real.logb 2 q) ≤ (p.rounds : ℝ) := by
  obtain ⟨gates, hgates⟩ := p.toPlan_linear_post
  obtain ⟨Q, hQ⟩ := ordered_bit_plan_phase_form p.toPlan p.rounds gates (fun t _ x => hgates t x)
  exact phase_polynomial_budget_round_lower Q hr ε hε hhalf p.read
    (fun i => by rw [hQ i, p.toPlan_state]; exact hs i)
    hq hqlog hsize (p.totalQueries_eq_sum ▸ hm)

end UQ1ToUQ7

end NPOracle.QuantumQuery.GateCompile
