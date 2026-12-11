import Theoretical.Bounds.NativeWorkLowerBound
import Theoretical.Circuits.EncodedOracleDAGTrace

/-! Clocked sequential unrolling for fixed-width, guarded oracle stages.
The transition circuit is the Boolean description of one step. The initial
circuit is charged, including hardwired advice. -/
noncomputable section

namespace NuSeal.NativeWork

open EncodedOracleDAG FiniteRealLaw WrapperResources EncodedOriginalNativeRoles
  EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator EncodedOriginalInstantiatedConfiguration
  NativeCCA Filter

def sites {σ : Signature} {n k : ℕ} (c : Circuit σ n k) :=
  c.program.constants + c.program.gates + c.program.calls

theorem sites_comp {σ : Signature} {n k r : ℕ} (a : Circuit σ n k) (b : Circuit σ k r) :
    sites (a.comp b) = sites a + sites b := by
  simp only [sites, Circuit.constants_comp, Circuit.gates_comp, Circuit.calls_comp]
  omega

set_option maxHeartbeats 1600000 in
private theorem observe_rewired {σ : Signature} {n w r : ℕ} (sem : Semantics σ)
    (p : Program σ n w) (f : Fin n → Fin r) (x : Bits r)
    (test : Bits w → List (Event σ) → ℝ) :
    (rewireProgram p f).program.observe sem x
      (fun a es => test (a ∘ (rewireProgram p f).output) es) =
      p.observe sem (x ∘ f) test := by
  induction p with
  | inputs => simp only [rewireProgram, Circuit.select, Program.observe_inputs]
  | const prev b ih =>
    simpa only [rewireProgram, Program.observe_const, Function.comp_def, appendBit_rewire] using
      ih (fun a es => test (appendBit a b) es)
  | nand prev left right ih =>
    simpa only [rewireProgram, Program.observe_nand, Function.comp_def, appendBit_rewire] using
      ih (fun a es => test (appendBit a (!(a left && a right))) es)
  | oracle prev op args enable ih =>
    simpa only [rewireProgram, Program.observe_oracle, Function.comp_def, append_rewire] using
      ih (fun a es =>
        if a enable then (sem op (fun i => a (args i))).expect
          (fun b => test (Fin.append a b) (es ++ [⟨op,fun i => a (args i)⟩]))
        else test (Fin.append a (fun _ => false)) es)

def observeCircuit {σ : Signature} {n k : ℕ} (sem : Semantics σ)
    (c : Circuit σ n k) (x : Bits n) (test : Bits k → List (Event σ) → ℝ) :=
  c.program.observe sem x (fun y es => test (y ∘ c.output) es)

theorem observeCircuit_comp {σ : Signature} {n k r : ℕ} (sem : Semantics σ)
    (p : Circuit σ n k) (q : Circuit σ k r) (x : Bits n)
    (test : Bits r → List (Event σ) → ℝ) :
    observeCircuit sem (p.comp q) x test =
      observeCircuit sem p x (fun a ep =>
        observeCircuit sem q a (fun b eq => test b (ep ++ eq))) := by
  unfold observeCircuit Circuit.comp
  rw [Program.observe_compose]
  apply Program.observe_congr
  intro a ep
  exact observe_rewired sem q.program p.output a
    (fun b eq => test (b ∘ q.output) (ep ++ eq))

/-- A stage with a fixed-width tape word, a charged setup, a single
guarded transition network, and a fixed output projection. -/
structure ClockedOracleStage (σ : Signature) (input output : ℕ) where
  tapeWidth : ℕ
  setup : Circuit σ input tapeWidth
  transition : Circuit σ tapeWidth tapeWidth
  read : Fin output → Fin tapeWidth
  ticks : ℕ

namespace ClockedOracleStage
variable {σ : Signature} {input output : ℕ}
  (m : ClockedOracleStage σ input output)

def runSteps (sem : Semantics σ) : ℕ → Bits m.tapeWidth → FiniteRealLaw (Bits m.tapeWidth)
  | 0, x => pure x
  | t+1, x => (runSteps sem t x).bind (m.transition.eval sem)

def run (sem : Semantics σ) (x : Bits input) : FiniteRealLaw (Bits output) :=
  ((m.setup.eval sem x).bind (m.runSteps sem m.ticks)).map (fun tape => tape ∘ m.read)

def unroll : ℕ → Circuit σ m.tapeWidth m.tapeWidth
  | 0 => Circuit.select id
  | t+1 => (unroll t).comp m.transition

theorem unroll_eval (sem : Semantics σ) (t : ℕ) (x : Bits m.tapeWidth) :
    (m.unroll t).eval sem x = m.runSteps sem t x := by
  induction t with
  | zero =>
    change (FiniteRealLaw.pure x).map id = FiniteRealLaw.pure x
    exact law_map_pure x id
  | succ t ih => rw [unroll, Circuit.eval_comp, ih, runSteps]

def compile : Circuit σ input output :=
  (m.setup.comp (m.unroll m.ticks)).mapOutput m.read

theorem compile_eval (sem : Semantics σ) (x : Bits input) :
    m.compile.eval sem x = m.run sem x := by
  simp only [compile, Circuit.eval_mapOutput, Circuit.eval_comp, unroll_eval, run]

/-- Observe the sequential execution directly, keeping the ordered queries
as well as the output bits. Disabled oracle sites produce no query. -/
def observeSteps (sem : Semantics σ) :
    ℕ → Bits m.tapeWidth → (Bits m.tapeWidth → List (Event σ) → ℝ) → ℝ
  | 0, x, test => test x []
  | t+1, x, test => observeSteps sem t x (fun a ep =>
      observeCircuit sem m.transition a (fun b eq => test b (ep ++ eq)))

private theorem unroll_observe (sem : Semantics σ) (t : ℕ) (x : Bits m.tapeWidth)
    (test : Bits m.tapeWidth → List (Event σ) → ℝ) :
    observeCircuit sem (m.unroll t) x test = m.observeSteps sem t x test := by
  induction t generalizing test with
  | zero => simp only [unroll, observeCircuit, Circuit.select, Program.observe_inputs, Function.comp_id, observeSteps]
  | succ t ih => rw [unroll, observeCircuit_comp, ih, observeSteps]

theorem compile_observe (sem : Semantics σ) (x : Bits input)
    (test : Bits output → List (Event σ) → ℝ) :
    m.compile.program.observe sem x (fun y es => test (y ∘ m.compile.output) es) =
      observeCircuit sem m.setup x (fun a ep =>
        m.observeSteps sem m.ticks a (fun b eq => test (b ∘ m.read) (ep ++ eq))) := by
  change observeCircuit sem (m.setup.comp (m.unroll m.ticks)) x
    (fun y es => test (y ∘ m.read) es) = _
  rw [observeCircuit_comp]
  simp only [unroll_observe]

private theorem unroll_sites (t : ℕ) : sites (m.unroll t) = t * sites m.transition := by
  induction t with
  | zero => simp [unroll, sites, Circuit.select, Program.constants, Program.gates, Program.calls]
  | succ t ih => rw [unroll, sites_comp, ih, Nat.succ_mul]

theorem compile_sites : sites m.compile = sites m.setup + m.ticks * sites m.transition := by
  change sites (m.setup.comp (m.unroll m.ticks)) = _
  rw [sites_comp, unroll_sites]

def charge : ℕ := m.tapeWidth + sites m.setup + sites m.transition + m.ticks

end ClockedOracleStage

structure ClockedCCA {p c : ℕ} (base : ClassicalOracleBackend.Primitive (p+1) c) (ell tag : ℕ) where
  context : ℕ
  state : ℕ
  first : ClockedOracleStage (Frontend.Sig base ell tag) (p+context) (2+state)
  second : ClockedOracleStage (Frontend.Sig base ell tag)
    ((p+context)+(state+TableLogic.cipherWidth (ell*c) tag)) 1

namespace ClockedCCA
variable {p c ell tag : ℕ} {base : ClassicalOracleBackend.Primitive (p+1) c}
  (m : ClockedCCA base ell tag)

def compile : StagePair base ell tag := ⟨m.context,m.state,m.first.compile,m.second.compile⟩

def charge : ℕ := m.context+m.state+m.first.charge+m.second.charge

theorem compile_work_le : m.compile.work ≤ 3*(m.charge+1)^2 := by
  let W := m.charge
  have hi : m.context+m.state+sites m.first.setup+sites m.second.setup ≤ W := by
    dsimp [W, charge, ClockedOracleStage.charge]
    omega
  have ht0 : m.first.ticks ≤ W := by dsimp [W, charge, ClockedOracleStage.charge]; omega
  have ht1 : m.second.ticks ≤ W := by dsimp [W, charge, ClockedOracleStage.charge]; omega
  have hs0 : sites m.first.transition ≤ W := by dsimp [W, charge, ClockedOracleStage.charge]; omega
  have hs1 : sites m.second.transition ≤ W := by dsimp [W, charge, ClockedOracleStage.charge]; omega
  have h0 := Nat.mul_le_mul ht0 hs0
  have h1 := Nat.mul_le_mul ht1 hs1
  have hw : m.compile.work = m.context+m.state+sites m.first.setup+sites m.second.setup+
      m.first.ticks*sites m.first.transition+m.second.ticks*sites m.second.transition := by
    have ha := m.first.compile_sites
    have hb := m.second.compile_sites
    dsimp [StagePair.work, compile, sites] at *
    omega
  change m.compile.work ≤ 3*(W+1)^2
  rw [hw]
  nlinarith only [hi, h0, h1]

end ClockedCCA

variable {codeWidth : ℕ → ℕ}
  (obf : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) codeWidth)
  (poly : ClassicalOracleBackend.PolynomialFamily obf)
  (ev : EvaluatorFamily (IOFamily.standard obf poly)) (ot : OTFamily)

private theorem cap_le_scale (δ : ℝ) (n : ℕ) : cap δ n ≤ scale δ n := by
  apply (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_ceil ((n:ℝ)^δ)))).trans
  rw [Real.rpow_natCast,show (2:ℝ)^⌈(n:ℝ)^δ⌉₊ = ((2^⌈(n:ℝ)^δ⌉₊:ℕ):ℝ) by norm_cast,Nat.floor_natCast]
  exact Nat.le_add_left _ _

/-- The polynomial compilation overhead is absorbed by increasing the
circuit exponent strictly within the same primitive security region. -/
theorem clocked_cca2_time_lower_bound {δ σIO σOT : ℝ}
    (so : OTPrivacy ot σOT)
    (ss : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev ot).sourceRole σIO)
    (sg : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev ot).gcRole σIO)
    (perfect : ev.Perfect)
    (hδ : 0 < δ) (hreg : δ < min 1 (min σIO (σOT/(degree (firstSize ot).degree : ℝ))))
    (b e : ℕ) (hb : 0 < b) :
    ∃ cutoff, ∀ n, cutoff ≤ n → ∀ legal : ActualRoleLegalIndex n,
      ∀ m : ClockedCCA (SourceFamily.encryption obf poly ev ot n) (max 1 n) n,
      (inverseThreshold b e n : ℝ) ≤ Stages.gap m.compile legal.1 → cap δ n < m.charge := by
  obtain ⟨ε,hδε,hε⟩ := exists_between hreg
  obtain ⟨hε1,hrest⟩ := lt_min_iff.mp hε
  obtain ⟨hεIO,hεOT⟩ := lt_min_iff.mp hrest
  have hd : (0 : ℝ) < degree (firstSize ot).degree := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  have hex : (degree (firstSize ot).degree : ℝ)*ε < σOT := by
    simpa only [mul_comm] using (lt_div_iff₀ hd).mp hεOT
  obtain ⟨cut,secure⟩ := cca2_lower_bound obf poly ev ot so ss sg perfect
    (hδ.trans hδε) hε1 hεIO hex b e hb
  obtain ⟨fit,hfit⟩ := eventually_atTop.mp (local_fit ⟨3,2⟩ hδ hδε)
  refine ⟨max cut fit,fun n hn legal m high => lt_of_not_ge fun small => ?_⟩
  have mapped := m.compile_work_le.trans ((Monomial.mk 3 2).eval_mono (small.trans (cap_le_scale δ n)))
  exact (not_lt_of_ge (mapped.trans (hfit n (by omega)))) (secure n (by omega) legal m.compile high)

/-- A polynomial bound on the full charged description in terms of index and
clock suffices for the same exponent on the clock itself. -/
theorem sequential_clock_lower_bound {δ σIO σOT : ℝ}
    (so : OTPrivacy ot σOT)
    (ss : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev ot).sourceRole σIO)
    (sg : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev ot).gcRole σIO)
    (perfect : ev.Perfect)
    (hδ : 0 < δ) (hreg : δ < min 1 (min σIO (σOT/(degree (firstSize ot).degree : ℝ))))
    (budget : Monomial) (b e : ℕ) (hb : 0 < b) :
    ∃ cutoff, ∀ n, cutoff ≤ n → ∀ legal : ActualRoleLegalIndex n,
      ∀ (ticks : ℕ) (m : ClockedCCA (SourceFamily.encryption obf poly ev ot n) (max 1 n) n),
      m.charge ≤ budget.eval (n+ticks) →
      (inverseThreshold b e n : ℝ) ≤ Stages.gap m.compile legal.1 → cap δ n < ticks := by
  obtain ⟨ε,hδε,hε⟩ := exists_between hreg
  obtain ⟨cut,secure⟩ := clocked_cca2_time_lower_bound obf poly ev ot so ss sg perfect
    (hδ.trans hδε) hε b e hb
  let p := Monomial.mk 2 1
  obtain ⟨bound,fit⟩ := eventually_atTop.mp (local_fit (budget.comp p) hδ hδε)
  refine ⟨max cut bound,fun n hn legal ticks m charged high => lt_of_not_ge fun small => ?_⟩
  have hsize : n+ticks ≤ p.eval (scale δ n) := by
    have hn' := le_scale δ n
    have ht := small.trans (cap_le_scale δ n)
    simp only [p, Monomial.eval, pow_one]
    omega
  have hwork := charged.trans (budget.eval_mono hsize)
  have hcompiled := hwork.trans (budget.eval_comp p (scale δ n))
  exact (not_lt_of_ge (hcompiled.trans (fit n (by omega)))) (secure n (by omega) legal m high)

end NuSeal.NativeWork
