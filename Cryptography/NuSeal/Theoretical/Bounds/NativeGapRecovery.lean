import Theoretical.Bounds.NativeGapGame
import Theoretical.Bounds.NativeWorkPrivacy

noncomputable section
namespace NuSeal.NativeCCA.SourceFamily
open EncodedOracleDAG FiniteRealLaw WrapperResources NativeWork Filter
open EncodedOriginalNativeRoles EncodedOriginalNativeIOBounds EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration NandMachineFamilyResources
open EncodedClassicalOriginalRecoveryAdmitted EncodedOriginalPrimitiveAdmissions
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
local instance (n : ℕ) : NeZero (max 1 n) := ⟨by omega⟩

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

variable {ξ w : ℝ} (hξ : 0 < ξ) (hwpos : 0 < w) (hξw : ξ ≤ w) (hw1 : w < 1)
  (hw : Within (scale w) (stageWork obfuscate hObfuscate evaluator ot source0 source1))

include hξ hwpos hξw hw1 hw in
/-- A successful actual CCA2 pair yields a checked solver at the same index,
with a fresh finite repetition schedule chosen for that index. -/
theorem stretched_solver {σI σO τI τO : ℝ} (hi : w < σI) (ho : w < σO)
    (hI : ξ < τI) (hO : ξ < τO) (so : OTPrivacy ot σO)
    (ss : IOPrivacy (IOFamily.standard obfuscate hObfuscate) (configuration obfuscate hObfuscate evaluator ot).sourceRole σI)
    (sg : IOPrivacy (IOFamily.standard obfuscate hObfuscate) (configuration obfuscate hObfuscate evaluator ot).gcRole σI)
    (ds : DecaysOn ActualRoleLegalIndex τO so.senderGap) (dr : DecaysOn ActualRoleLegalIndex τO so.receiverGap)
    (di : DecaysOn (fun l => l ∈ actualRoleIndices (configuration obfuscate hObfuscate evaluator ot).sourceRole) τI ss.gap)
    (dg : DecaysOn (fun l => l ∈ actualRoleIndices (configuration obfuscate hObfuscate evaluator ot).gcRole) τI sg.gap)
    (perfect : evaluator.Perfect) :
    let solve := fun n (h : 16 ≤ n) => solver obfuscate hObfuscate evaluator ot source0 source1
      (SourceCCA.coordinate obfuscate hObfuscate evaluator ot source0 source1 perfect) (bitDen ξ n) 0 (bitDen_pos ξ n) n h
    ∃ z : Monomial, ∃ cutoff, ∀ n (hn : 16 ≤ n),
      (solve n hn).measuredResource ≤ z.eval (scale w n) ∧
      EncodedOTSupportMenu.SolverNo hn (QuantumOracleBackend.fromClassical (solve n hn)) ∧
      (ActualRoleLegalIndex n → cutoff ≤ n →
        stretched ξ n ≤ SourceCCA.advantage obfuscate hObfuscate evaluator ot source0 source1 n →
        EncodedOTSupportMenu.SolverYes hn (QuantumOracleBackend.fromClassical (solve n hn))) := by
  let coord := SourceCCA.coordinate obfuscate hObfuscate evaluator ot source0 source1 perfect
  let cfg := configuration obfuscate hObfuscate evaluator ot
  let g := graph obfuscate hObfuscate evaluator ot
  let prog := programs obfuscate hObfuscate evaluator ot source0 source1 coord
  let src := EncodedINDClassicalNative.Family.source obfuscate hObfuscate evaluator ot
  let L := fun n => CompiledPublicData.length (g n) n
  let K := fun n => EncodedCommonOracle.Original.Resources.knownLength (g n) n
  let R := fun n => ot.receiverTape (otRole n)
  let P := fun n => EncodedCommonOracle.Original.Resources.payloadLength (g n) n
  have hm := graph_polynomial obfuscate hObfuscate evaluator ot
  have hL : PolynomiallyBounded L := generated_witness_polynomiallyBounded _ _ _ g hm
  have hK : PolynomiallyBounded K := EncodedCommonOracle.Original.Resources.known_polynomiallyBounded _ _ _ g hm
  have hR : PolynomiallyBounded R := polynomiallyBounded_comp ot.receiverTape_poly otRole_polynomial
  have hP : PolynomiallyBounded P := EncodedCommonOracle.Original.Resources.payload_polynomiallyBounded _ _ _ g hm
  have seed := Within.of_poly (le_scale w) (show PolynomiallyBounded (fun n : ℕ => max 1 n) from
    ⟨⟨1,1⟩,fun n => by simp [Monomial.eval]⟩)
  obtain ⟨q,z,adm,cost⟩ := schedule_prices obfuscate hObfuscate evaluator ot source0 source1 coord
    (scale_injective hwpos.le) (le_scale w) seed hw (bitDen ξ) 0 (bitDen_pos ξ) (within_bitDen hξ hξw)
  obtain ⟨ms,hs⟩ := eventually_atTop.mp di
  obtain ⟨mg,hg⟩ := eventually_atTop.mp dg
  let B := bitDen ξ
  suffices eventual : ∀ᶠ n : ℕ in atTop, ∀ legal : ActualRoleLegalIndex n,
      stretched ξ n ≤ SourceCCA.advantage obfuscate hObfuscate evaluator ot source0 source1 n →
      EncodedOTSupportMenu.SolverYes legal.1 (QuantumOracleBackend.fromClassical
        (solver obfuscate hObfuscate evaluator ot source0 source1 coord (B n) 0 (bitDen_pos ξ n) n legal.1)) by
    obtain ⟨cut,hcut⟩ := eventually_atTop.mp eventual
    exact ⟨z,cut,fun n hn => ⟨cost n hn,solver_no _ _ _ _ _ _ coord _ _ _ n hn,fun legal large => hcut n large legal⟩⟩
  filter_upwards [local_fit q hwpos hi, local_fit q hwpos ho,
    stretched_threshold obfuscate hObfuscate evaluator ot source0 source1 hξ hwpos hξw hw1 hw,
    extraction_losses hξ hI hO (bitDen_pos ξ) (within_bitDen hξ le_rfl) L K R P hL hK hR hP,
    ds, dr, eventually_ge_atTop (max ms mg)] with n fitI fitO stat losses hos hor far
  intro legal gap
  have lower := roles_lower obfuscate hObfuscate evaluator ot n
  have isrc := (hs (cfg.sourceRole n) (((le_max_left ms mg).trans far).trans lower.1) ⟨n,legal,rfl⟩).trans
    (stretched_antitone (hξ.trans hI).le lower.1)
  have igc := (hg (cfg.gcRole n) (((le_max_right ms mg).trans far).trans lower.2.2.2) ⟨n,legal,rfl⟩).trans
    (stretched_antitone (hξ.trans hI).le lower.2.2.2)
  obtain ⟨small,ep,mgap⟩ := losses _ _ _ _ (hos legal) (hor legal) igc isrc
  let bound := Monomial.const (q.eval (scale w n))
  have sec := priced_security obfuscate hObfuscate evaluator ot source0 source1 coord so ss sg perfect n legal.1 legal bound
    (by simpa [bound] using fitO)
    (by simpa [bound] using fitI.trans (cap_mono (hwpos.trans hi).le lower.1))
    (by simpa [bound] using fitI.trans (cap_mono (hwpos.trans hi).le lower.2.2.2))
  have bit := SourceCCA.cpa_threshold obfuscate hObfuscate evaluator ot source0 source1 perfect n legal.1 _ (stat.trans gap)
  obtain ⟨_,mass⟩ := threshold_goodMass obfuscate hObfuscate evaluator ot source0 source1 coord (B n) 0 (bitDen_pos ξ n) legal bit
  let data := originalData g (fun i => ot.programs (otRole i)) prog src (fun i => ot.correct (otRole i)) n legal.1
  obtain ⟨hl,hk,hp⟩ := EncodedClassicalOriginalRecoveryEventual.sizes_toOriginal
    (ReceiverInstance.mk (g n) (prog n).toQuantum (QuantumOracleBackend.fromClassical (src n)) (ot.correct (otRole n))) legal.1
    (by simp only [SourceProgramSerialization.sourceFamilyLength,dite_eq_left legal.1])
    (by simp only [SourceProgramSerialization.sourceFamilyCapacity,dite_eq_left legal.1])
  change CompiledPublicData.length data.graph n = L n at hl
  change EncodedCommonOracle.Original.Resources.knownLength data.graph n = K n at hk
  change EncodedCommonOracle.Original.Resources.payloadLength data.graph n = P n at hp
  apply EncodedOTSupportMenu.solverYes_of_original_success
  intro input yes
  rw [QuantumOracleBackend.fromClassical_law]
  unfold solver
  rw [EncodedClassicalOriginalConditionalMain.solver_law_eq]
  apply actual_at_index g (fun i => ot.programs (otRole i)) (fun i => ot.correct (otRole i)) prog src
    (fun i => ot.correct (otRole i)) (2*B n) 0 (Nat.mul_pos (by decide) (bitDen_pos ξ n)) bound n legal.1 (adm n)
    _ _ _ _ _ _ sec.outerSender sec.outerReceiver sec.imageSender small sec.imageReceiver sec.gcIO sec.sourceIO sec.sourceCorrect
    (inverseThreshold (B n) 0 n) (inverseThreshold_pos _ _ _ (bitDen_pos ξ n)) _ _ mass input yes
  · change KE.endpointLoss (CompiledPublicData.length data.graph n)
      (EncodedCommonOracle.Original.Resources.knownLength data.graph n) (R n) _ _ _ ≤
      (orientedThreshold (inverseThreshold (2*B n) 0 n) (EncodedCommonOracle.Original.Resources.payloadLength data.graph n) : ℝ)/16
    simpa only [hl,hk,hp] using ep
  · change (CompiledPublicData.length data.graph n : ℝ)*_ + _ ≤ _
    simpa only [hl] using mgap

end NuSeal.NativeCCA.SourceFamily
