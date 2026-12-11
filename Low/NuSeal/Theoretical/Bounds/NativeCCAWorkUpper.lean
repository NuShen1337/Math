import Theoretical.Bounds.NativeCCAFieldCircuit
import Theoretical.Bounds.NativeCCAPublicFieldBound
import Theoretical.Bounds.NativeGapDecay

/-! Unconditional circuit-size upper bound for the actual honest-key CCA2 half-gap. -/
noncomputable section
namespace NuSeal.NativeCCA.PublicFields
open EncodedOracleDAG FiniteRealLaw NativeWork
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private def targetPins (x ell c t : ℕ) : Fin (t+1) → Fin (x+(0+TableLogic.cipherWidth (ell*c) t)) :=
  Fin.addCases (fun i => ((TableLogic.confirmationWire (ell*c) t i).natAdd 0).natAdd x)
    (fun _ => ((TableLogic.maskedWire (ell*c) t).natAdd 0).natAdd x)

private theorem target_fields {x ell c t : ℕ} (input : Bits x) (st : Bits 0) (ct : FrontendCodec.Cipher ell c t) :
    Frontend.secondInput input st ct ∘ targetPins x ell c t = packed ct.confirmation ct.masked := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Function.comp_def,targetPins,Fin.addCases_left,Fin.addCases_right,Frontend.secondInput,packed,
      Fin.append_left,Fin.append_right,FrontendCodec.encodeCipher,TableLogic.encodeCipher,TableLogic.confirmationWire,
      TableLogic.maskedWire,FrontendCodec.flatCipher]

private def pair {p c : ℕ} (base : ClassicalOracleBackend.Primitive (p+1) c) (t : ℕ)
    {ell : ℕ} (seeds : List (Word ell)) : StagePair base ell t :=
  ⟨0,0,EncodedKEHybrid.advice (p+0) (fun i : Fin 2 => decide (i=1)),
    rows (targetPins (p+0) ell c t) seeds⟩

private theorem pair_work {p c ell t : ℕ} (base : ClassicalOracleBackend.Primitive (p+1) c)
    (seeds : List (Word ell)) :
    (pair base t seeds).work = 3+seeds.length*(2*ell+7*t+15) := by
  obtain ⟨hk,hg,hq⟩ := rows_counts (base := base) (targetPins (p+0) ell c t) seeds
  simp only [StagePair.work,pair,EncodedKEHybrid.advice_constants,EncodedKEHybrid.advice_gates,
    EncodedKEHybrid.advice_calls,hk,hg,hq]
  ring

private theorem real_view {p c n : ℕ} (base : ClassicalOracleBackend.Primitive (p+1) c)
    (S : Finset (Word n)) (enc : Word n → Frontend.Tape base n → Frontend.Core n c)
    (dec : Frontend.Core n c → Option (Word n)) (s : Word n) (b : Bool) (input : Bits (p+0)) :
    let a := pair base n S.toList
    GameGap.realProbability enc dec s b (Frontend.first a.first input) (Frontend.second a.second input) =
    (uniform (Word n → InteractionLazy.Bundle (Frontend.Tape base n) (Word n))).prob
      (PublicFieldBound.observed S enc s b) := by
  dsimp only
  rw [Frontend.realProbability_eq,Frontend.realProbability]
  congr 1
  funext f
  apply propext
  let o := InteractionLazy.oracles f
  let a := pair base n S.toList
  let pre := Frontend.run o (fun _ => decryptionOracle enc dec o none) a.first.program input []
  let st := Frontend.readFirst (pre.1 ∘ a.first.output)
  have hpre : pre.1 ∘ a.first.output = fun i : Fin 2 => decide (i=1) :=
    run_outputs o _ a.first input [] (EncodedKEHybrid.advice_eval _ _ _ _)
  have choice : Interaction.chosen b st.1 = b := by
    dsimp only [st]
    rw [hpre]
    cases b <;> rfl
  let ch := encrypt enc o s (Interaction.chosen b st.1)
  let u := Frontend.secondInput input st.2 ch
  let pins := targetPins (p+0) n c n
  have post := run_outputs o (decryptionOracle enc dec o (some ch)) a.second u pre.2
    (rows_eval o _ pins S.toList u)
  change ((Frontend.run o (fun _ => decryptionOracle enc dec o (some ch)) a.second.program u pre.2).1 ∘
    a.second.output) 0 = true ↔ _
  rw [post,decide_eq_true_eq]
  change (∃ k ∈ S.toList, Frontend.secondInput input st.2 ch ∘ targetPins (p+0) n c n =
    packed (o.confirm k) (o.pad k)) ↔ _
  rw [target_fields,show ch = encrypt enc o s b by simp only [ch,choice]]
  simp only [Finset.mem_toList,packed_eq]
  change (∃ k ∈ S, (_,_) = (o.confirm k,o.pad k)) ↔
    ∃ k : S, (o.confirm k,o.pad k) = (_, _)
  exact ⟨fun ⟨k,hk,e⟩ => ⟨⟨k,hk⟩,e.symm⟩,fun ⟨k,e⟩ => ⟨k,k.property,e.symm⟩⟩

private theorem mean_view {p c n : ℕ} {Key : Type*} [Fintype Key]
    (base : ClassicalOracleBackend.Primitive (p+1) c) (S : Finset (Word n))
    (keys : FiniteRealLaw Key) (pub : Key → Bits p) (dec : Key → Bits c → Option Bool) (b : Bool) :
    let a := pair base n S.toList
    GlobalReduction.realMean keys (uniform (Bits 0)) pub (ResponseAlignment.bitEnc base) dec
      (ResponseGame.first base a.first) (ResponseGame.second base a.second) b =
      PublicFieldBound.acceptance S (fun _ (_ : Frontend.Tape base n) => ()) b := by
  dsimp only
  unfold GlobalReduction.realMean
  rw [← expect_const keys (PublicFieldBound.acceptance S (fun _ (_ : Frontend.Tape base n) => ()) b)]
  apply expect_congr
  intro key
  apply expect_congr
  intro seed
  simp only [ResponseGame.first,ResponseGame.second,real_view,expect_const]
  rfl

open EncodedOriginalPayload EncodedOriginalQuantumPrograms EncodedClassicalOriginalRecoveryData
private theorem transported {sg mg N r k fg outerRT outerST keyWidth codeWidth responseWidth a capacity ell : ℕ}
    (data : EncodedOriginalNativeHonestData.Data sg mg N r k fg codeWidth a capacity)
    (outer : EncodedOTPrograms.Programs outerRT outerST keyWidth responseWidth) (ok : outer.Correct)
    {ST V : Type*} [Fintype ST] [Nonempty ST] [Fintype V] (image : CircuitOT r k fg ST V)
    (hN : 16 ≤ N) (ha : a=SourcePaddingCircuit.originalLength N hN)
    (hc : capacity=SourcePaddingCircuit.originalCapacity N hN) (he : ell=N) {η : ℝ} (hη : η ≤ 1/4) :
    ∃ z : StagePair (SourceTransport.base data outer image) ell N,
      z.work = 3+⌈4*(2:ℝ)^N*η⌉₊*(9*N+15) ∧ η ≤
        SourceTransport.ccaAdvantage data outer ok image z.first z.second hN ha hc := by
  subst ell
  subst a
  subst capacity
  let base := SourceTransport.base data outer image
  obtain ⟨S,hS,hgap⟩ := PublicFieldBound.rows_for_half_gap (n := N) (Tape := Frontend.Tape base N) (Core := Unit) hη
  refine ⟨pair base N S.toList,?_,?_⟩
  · rw [pair_work,Finset.length_toList,hS]
    ring
  · let keys := OriginalAlgorithms.fullKeyGen N hN data.graph (OuterRT := EncodedOracleDAG.Bits outerRT)
        (fun code => data.source.law code.serialize.bits)
    let pub := fun sample => encodePublicDescription data.graph N keyWidth
        (OriginalAlgorithms.publicProjection N hN data.graph (outer.toOT ok).first sample) (fun i : Fin 0 => i.elim0)
    let dec := RawEncryption.rawDecrypt hN data.graph outer data.execute ok
    let z := pair base N S.toList
    change η ≤ |(GlobalReduction.realMean keys (uniform (EncodedOracleDAG.Bits 0)) pub (ResponseAlignment.bitEnc base) dec
      (ResponseGame.first base z.first) (ResponseGame.second base z.second) true -
      GlobalReduction.realMean keys (uniform (EncodedOracleDAG.Bits 0)) pub (ResponseAlignment.bitEnc base) dec
      (ResponseGame.first base z.first) (ResponseGame.second base z.second) false)/2|
    rw [mean_view base S keys pub dec true,mean_view base S keys pub dec false]
    exact hgap _

end NuSeal.NativeCCA.PublicFields

namespace NuSeal.NativeWork
open NativeCCA EncodedOriginalNativeRoles EncodedOriginalNativeEvaluator EncodedOriginalNativeIOBounds
open EncodedOriginalInstantiatedConfiguration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {width : ℕ → ℕ}
  (obf : ClassicalOracleBackend.Family (fun l => 3*UniversalNand.descriptionBits (l+1) (l+3)) width)
  (poly : ClassicalOracleBackend.PolynomialFamily obf)
  (ev : EvaluatorFamily (IOFamily.standard obf poly)) (ot : OTFamily)

/-- A finite upper bound for an actual stage pair under the unconditioned native key law. -/
theorem cca2_upper (n : ℕ) (hn : 16 ≤ n) {η : ℝ} (hη : η ≤ 1/4) :
    ∃ a : Stages obf poly ev ot n, a.work = 3+⌈4*(2:ℝ)^n*η⌉₊*(9*n+15) ∧ η ≤ a.gap hn :=
  PublicFields.transported (EncodedOriginalNativeHonestData.honestData obf poly ev ot n)
    (ot.programs (otRole n)) (ot.correct (otRole n)) (ot.image (otRole n)) hn
    (by simp only [SourceProgramSerialization.sourceFamilyLength,dite_eq_left hn])
    (by simp only [SourceProgramSerialization.sourceFamilyCapacity,dite_eq_left hn])
    (max_eq_right (by omega : 1 ≤ n)) hη

/-- The small-advantage specialization, with the exact exponent saved in the row budget. -/
theorem cca2_upper_stretched (n : ℕ) (hn : 16 ≤ n) {ξ : ℝ} (h : 2 ≤ (n:ℝ)^ξ) :
    ∃ a : Stages obf poly ev ot n,
      a.work = 3+⌈4*(2:ℝ)^((n:ℝ)-(n:ℝ)^ξ)⌉₊*(9*n+15) ∧ stretched ξ n ≤ a.gap hn := by
  have h4 : (4:ℝ) ≤ (2:ℝ)^((n:ℝ)^ξ) := calc
    _ = (2:ℝ)^(2:ℝ) := by norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  have ht : stretched ξ n ≤ (1:ℝ)/4 := one_div_le_one_div_of_le (by norm_num) h4
  obtain ⟨a,sz,hi⟩ := cca2_upper obf poly ev ot n hn ht
  refine ⟨a,?_,hi⟩
  have hr : 4*(2:ℝ)^n*stretched ξ n = 4*(2:ℝ)^((n:ℝ)-(n:ℝ)^ξ) := by
    rw [stretched,Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_natCast]
    ring
  simpa only [hr] using sz

/-- In particular the endpoint ξ = 1 costs only four rows. -/
theorem cca2_upper_endpoint (n : ℕ) (hn : 16 ≤ n) :
    ∃ a : Stages obf poly ev ot n, a.work = 36*n+63 ∧ stretched 1 n ≤ a.gap hn := by
  have h : (2:ℝ) ≤ (n:ℝ)^(1:ℝ) := by
    rw [Real.rpow_one]
    exact_mod_cast (show 2 ≤ n by omega)
  obtain ⟨a,sz,hi⟩ := cca2_upper_stretched obf poly ev ot n hn h
  refine ⟨a,?_,hi⟩
  norm_num at sz
  omega

end NuSeal.NativeWork

#print axioms NuSeal.NativeWork.cca2_upper
#print axioms NuSeal.NativeWork.cca2_upper_stretched
#print axioms NuSeal.NativeWork.cca2_upper_endpoint
