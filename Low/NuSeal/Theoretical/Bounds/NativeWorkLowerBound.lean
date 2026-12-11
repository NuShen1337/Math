import Theoretical.Bounds.NativeWorkGame
import Theoretical.Bounds.NativeWorkReceiver

/-! A lower bound for the actual two-stage honest-key CCA2 game of native NuSeal. -/
noncomputable section
namespace NuSeal.NativeWork
open EncodedOracleDAG WrapperResources EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds
open EncodedOriginalNativeEvaluator EncodedOriginalInstantiatedConfiguration NativeCCA
open Exploration.SeededSourceMapCompatibility NativePaddingDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
attribute [local irreducible] Exploration.SupportRegCSPBridge.uniformPadding Complexity.growthExp Complexity.algF
local instance (n : ℕ) : NeZero (max 1 n) := ⟨by omega⟩

/-- A certified fixed repetition count for the very same support maps. -/
def repetitions : ℕ := Classical.choose constructed_band

/-- The first-message size envelope is derived from the supplied native OT syntax. -/
def firstSize (ot : OTFamily) : Monomial := Classical.choose
  (circuit_size_polynomial ot.receiverTape ot.keyWidth (fun n => (ot.image n).firstCircuit.val)
    ot.receiverTape_poly ot.keyWidth_poly ot.firstGates_poly)

theorem first_fits (ot : OTFamily) (n : ℕ) :
    let f := (ot.image n).firstCircuit.val
    f.gates + f.wires + ot.keyWidth n + 2 ≤ (firstSize ot).eval n :=
  Classical.choose_spec (circuit_size_polynomial ot.receiverTape ot.keyWidth (fun n => (ot.image n).firstCircuit.val)
    ot.receiverTape_poly ot.keyWidth_poly ot.firstGates_poly) n

/-- The NAND first message has one wire per input and gate. -/
theorem first_size_exact (ot : OTFamily) (n : ℕ) :
    let f := (ot.image n).firstCircuit.val
    f.gates + f.wires + ot.keyWidth n + 2 =
      2*f.gates + ot.receiverTape n + ot.keyWidth n + 3 := by
  let f := (ot.image n).firstCircuit.val
  have h : f.wires = 1+ot.receiverTape n+f.gates := f.program.wire_count
  change f.gates + f.wires + _ + 2 = 2*f.gates + _ + _ + 3
  omega

def degree (u : ℕ) := max 1 (u * sourceDegree repetitions)

/-- Expansion of the same graph and normalization powers used by `constructed_band`. -/
theorem degree_formula (u t p g : ℕ) :
    max 1 (u * coverPower (graphPower p g) t) = max 1 (4*u*t*p*(g+1)) := by
  unfold coverPower graphPower
  exact congrArg (max 1) (by ring)

variable {nativeCodeWidth : Nat → Nat}
  (obfuscate : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
  (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
  (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)
  {contextWidth stateWidth : Nat → Nat}
  (source0 : ∀ N, SamplingTwoStage.First (SourceFamily.encryption obfuscate hObfuscate evaluator ot N)
    (max 1 N) N (SourceFamily.publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
  (source1 : ∀ N, SamplingTwoStage.Second (SourceFamily.encryption obfuscate hObfuscate evaluator ot N)
    (max 1 N) N (SourceFamily.publicWidth obfuscate hObfuscate evaluator ot N+contextWidth N) (stateWidth N))
variable {δ σIO σOT : ℝ}
  (so : OTPrivacy ot σOT)
  (ss : IOPrivacy (IOFamily.standard obfuscate hObfuscate) (configuration obfuscate hObfuscate evaluator ot).sourceRole σIO)
  (sg : IOPrivacy (IOFamily.standard obfuscate hObfuscate) (configuration obfuscate hObfuscate evaluator ot).gcRole σIO)
  (perfect : evaluator.Perfect)

include so ss sg perfect in
/-- All sufficiently large legal indices defeat this nonuniform family at the given
inverse-polynomial threshold. An explicit first-message degree may replace the library envelope. -/
theorem cca_family (H u : ℕ) (fit : ∀ n, let f := (ot.image n).firstCircuit.val
      f.gates + f.wires + ot.keyWidth n + 2 ≤ H*(n+1)^u)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hio : δ < σIO) (hex : (degree u:ℝ)*δ < σOT)
    (hw : Within (scale δ) (SourceFamily.stageWork obfuscate hObfuscate evaluator ot source0 source1))
    (b e : ℕ) (hb : 0 < b) :
    ∃ cutoff, ∀ N, cutoff ≤ N → ActualRoleLegalIndex N →
      SourceCCA.advantage obfuscate hObfuscate evaluator ot source0 source1 N < inverseThreshold b e N := by
  obtain ⟨_,maps⟩ := Classical.choose_spec constructed_band
  obtain ⟨C,A,j,hC,hm⟩ := maps ot H u fit
  have hd : 1 ≤ degree u := le_max_left _ _
  have hd' : (1:ℝ) ≤ degree u := by exact_mod_cast hd
  have hot := (le_mul_of_one_le_left hδ.le hd').trans_lt hex
  obtain ⟨z,a,checked⟩ := SourceFamily.charged_cca_source obfuscate hObfuscate evaluator ot source0 source1 hδ hδ1 hw
    hio hot so ss sg perfect b e hb
  let good := fun n => (inverseThreshold b e n : ℝ) ≤ SourceCCA.advantage obfuscate hObfuscate evaluator ot source0 source1 n
  obtain ⟨m,hm'⟩ := exclude ot hδ so (C := C) (d := degree u) (A := A) (j := j)
    (by omega) hd hex hm good z a _ checked
  exact ⟨m,fun n hn legal => lt_of_not_ge (hm' n hn legal)⟩

section Pointwise
variable {pwWidth : Nat → Nat}
  (obf : ClassicalOracleBackend.Family
    (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) pwWidth)
  (poly : ClassicalOracleBackend.PolynomialFamily obf)
  (ev : EvaluatorFamily (IOFamily.standard obf poly)) (protocol : OTFamily)
/-- A single finite adversary with freely chosen context and retained-state widths. -/
structure StagePair {p c : ℕ} (base : ClassicalOracleBackend.Primitive (p+1) c) (ell tag : ℕ) where
  context : ℕ
  state : ℕ
  first : SamplingTwoStage.First base ell tag (p+context) state
  second : SamplingTwoStage.Second base ell tag (p+context) state

def StagePair.work {p c ell tag : ℕ} {base : ClassicalOracleBackend.Primitive (p+1) c}
    (a : StagePair base ell tag) :=
  a.context + a.state + a.first.program.constants + a.first.program.gates + a.first.program.calls +
  a.second.program.constants + a.second.program.gates + a.second.program.calls

abbrev Stages (n : ℕ) := StagePair (SourceFamily.encryption obf poly ev protocol n) (max 1 n) n

namespace Stages
variable {obf poly ev protocol} {n : ℕ}
def gap (a : Stages obf poly ev protocol n) (h : 16 ≤ n) : ℝ :=
  SourceTransport.ccaAdvantage (EncodedOriginalNativeHonestData.honestData obf poly ev protocol n)
    (protocol.programs (otRole n)) (protocol.correct (otRole n)) (protocol.image (otRole n)) a.first a.second h
    (by simp only [SourceProgramSerialization.sourceFamilyLength,dite_eq_left h])
    (by simp only [SourceProgramSerialization.sourceFamilyCapacity,dite_eq_left h])

def idle (n : ℕ) : Stages obf poly ev protocol n :=
  ⟨0,0,⟨_,.const (.inputs _) false,fun _ => Fin.last _⟩,⟨_,.const (.inputs _) false,fun _ => Fin.last _⟩⟩

theorem idle_work : (idle (obf := obf) (poly := poly) (ev := ev) (protocol := protocol) n).work = 2 := rfl
end Stages

/-- Turn eventual security of each nonuniform family into one cutoff for all
finite stage pairs, at an arbitrary real-valued threshold. -/
theorem pointwise_of_family (δ : ℝ) (η : ℕ → ℝ)
    (secure : ∀ a : (n : ℕ) → Stages obf poly ev protocol n,
      Within (scale δ) (fun n => (a n).work) →
      ∃ m, ∀ n, m ≤ n → ∀ legal : ActualRoleLegalIndex n, Stages.gap (a n) legal.1 < η n) :
    ∃ cutoff, ∀ n, cutoff ≤ n → ∀ legal : ActualRoleLegalIndex n, ∀ a : Stages obf poly ev protocol n,
      η n ≤ Stages.gap a legal.1 → cap δ n < a.work := by
  classical
  let bad (n : ℕ) := ∃ (h : ActualRoleLegalIndex n) (a : Stages obf poly ev protocol n),
    η n ≤ Stages.gap a h.1 ∧ a.work ≤ cap δ n
  let selected (n : ℕ) : Stages obf poly ev protocol n :=
    if h : bad n then Classical.choose (Classical.choose_spec h) else Stages.idle n
  have right {n : ℕ} (h : bad n) :
      η n ≤ Stages.gap (selected n) (Classical.choose h).1 ∧ (selected n).work ≤ cap δ n := by
    simpa only [selected,dite_eq_left h] using Classical.choose_spec (Classical.choose_spec h)
  have hwork : Within (scale δ) (fun n => (selected n).work) := by
    refine ⟨⟨2,1⟩,fun n => ?_⟩
    by_cases hit : bad n
    · have hc : cap δ n ≤ scale δ n := by
        apply (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (Nat.le_ceil ((n:ℝ)^δ)))).trans
        rw [Real.rpow_natCast,show (2:ℝ)^⌈(n:ℝ)^δ⌉₊ = ((2^⌈(n:ℝ)^δ⌉₊:ℕ):ℝ) by norm_cast,Nat.floor_natCast]
        exact Nat.le_add_left _ _
      have bound := (right hit).2.trans hc
      simp only [Monomial.eval,pow_one]
      omega
    · simp [selected,dite_eq_right hit,Stages.idle_work,Monomial.eval]
  obtain ⟨m,hm⟩ := secure selected hwork
  refine ⟨m,fun n large legal a gap => lt_of_not_ge (fun small => ?_)⟩
  have hit : bad n := ⟨legal,a,gap,small⟩
  have below := hm n large legal
  exact (not_lt_of_ge (right hit).1) below

/-- Pointwise size lower bound, with the quantifier over all actual circuits after the cutoff. -/
theorem cca2_lower_bound_of_first_size {δ σIO σOT : ℝ} (so : OTPrivacy protocol σOT)
    (ss : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev protocol).sourceRole σIO)
    (sg : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev protocol).gcRole σIO)
    (perfect : ev.Perfect) (H u : ℕ)
    (fit : ∀ n, let f := (protocol.image n).firstCircuit.val
      f.gates + f.wires + protocol.keyWidth n + 2 ≤ H*(n+1)^u)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hio : δ < σIO) (hex : (degree u:ℝ)*δ < σOT)
    (b e : ℕ) (hb : 0 < b) :
    ∃ cutoff, ∀ n, cutoff ≤ n → ∀ legal : ActualRoleLegalIndex n, ∀ a : Stages obf poly ev protocol n,
      (inverseThreshold b e n : ℝ) ≤ Stages.gap a legal.1 → cap δ n < a.work := by
  apply pointwise_of_family obf poly ev protocol δ (fun n => inverseThreshold b e n)
  intro a hwork
  obtain ⟨m,hm⟩ := cca_family obf poly ev protocol (fun n => (a n).first) (fun n => (a n).second)
    so ss sg perfect H u fit hδ hδ1 hio hex hwork b e hb
  refine ⟨m,fun n large legal => ?_⟩
  have below := hm n large legal
  rw [SourceCCA.advantage,dite_eq_left legal.1] at below
  exact below

/-- Closed over all non-security resource data using the native OT's derived envelope. -/
theorem cca2_lower_bound {δ σIO σOT : ℝ} (so : OTPrivacy protocol σOT)
    (ss : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev protocol).sourceRole σIO)
    (sg : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev protocol).gcRole σIO)
    (perfect : ev.Perfect) (hδ : 0 < δ) (hδ1 : δ < 1) (hio : δ < σIO)
    (hex : (degree (firstSize protocol).degree : ℝ)*δ < σOT) (b e : ℕ) (hb : 0 < b) :
    ∃ cutoff, ∀ n, cutoff ≤ n → ∀ legal : ActualRoleLegalIndex n, ∀ a : Stages obf poly ev protocol n,
      (inverseThreshold b e n : ℝ) ≤ Stages.gap a legal.1 → cap δ n < a.work :=
  cca2_lower_bound_of_first_size obf poly ev protocol so ss sg perfect _ _ (first_fits protocol)
    hδ hδ1 hio hex b e hb

/-- An explicit positive exponent for every supplied pair of positive primitive exponents. -/
theorem cca2_positive_exponent {σIO σOT : ℝ} (hI : 0 < σIO) (hO : 0 < σOT)
    (so : OTPrivacy protocol σOT)
    (ss : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev protocol).sourceRole σIO)
    (sg : IOPrivacy (IOFamily.standard obf poly) (configuration obf poly ev protocol).gcRole σIO)
    (perfect : ev.Perfect) (b e : ℕ) (hb : 0 < b) :
    let δ := min 1 (min σIO (σOT / (degree (firstSize protocol).degree : ℝ))) / 2
    0 < δ ∧ ∃ cutoff, ∀ n, cutoff ≤ n → ∀ legal : ActualRoleLegalIndex n, ∀ a : Stages obf poly ev protocol n,
      (inverseThreshold b e n : ℝ) ≤ Stages.gap a legal.1 → cap δ n < a.work := by
  let d : ℝ := degree (firstSize protocol).degree
  have hd : 0 < d := by
    change (0:ℝ) < (degree (firstSize protocol).degree : ℝ)
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
  let v := min 1 (min σIO (σOT/d))
  have pos : 0 < v := lt_min (by norm_num) (lt_min hI (div_pos hO hd))
  have lt : v/2 < v := by linarith
  have li : v ≤ σIO := (min_le_right _ _).trans (min_le_left _ _)
  have lo : v ≤ σOT/d := (min_le_right _ _).trans (min_le_right _ _)
  have hex : d*(v/2) < σOT := by
    rw [mul_comm]
    exact (lt_div_iff₀ hd).mp (lt.trans_le lo)
  have half_pos : 0 < v/2 := by positivity
  exact ⟨half_pos, cca2_lower_bound obf poly ev protocol so ss sg perfect half_pos
    (lt.trans_le (min_le_left _ _)) (lt.trans_le li) hex b e hb⟩

end Pointwise
end NuSeal.NativeWork

#print axioms NuSeal.NativeWork.cca2_lower_bound
#print axioms NuSeal.NativeWork.cca2_positive_exponent
#print axioms NuSeal.NativeWork.degree_formula
