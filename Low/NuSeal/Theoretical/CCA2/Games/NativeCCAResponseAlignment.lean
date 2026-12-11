import Theoretical.CCA2.Implementation.NativeCCAResponseResources

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! Connect the actual ciphertext-only response to the existing direct-list
fixed-coordinate kernel. The collector here is the original two-stage lazy
collector, instantiated with the actual guarded source circuits.
-/
namespace NuSeal.NativeCCA.ResponseAlignment
open EncodedOracleDAG ClassicalOracleBackend SamplingTwoStage FiniteRealLaw
open scoped Classical

theorem completion_uniform_empty {Key Value : Type*} [Fintype Key] [DecidableEq Key] [Fintype Value] [Nonempty Value] :
    ResidualOracle.completion (uniform Value) (LazyOracle.empty : LazyOracle.Cache Key Value) = uniform (Key → Value) := by
  have hf : ResidualOracle.fill (LazyOracle.empty : LazyOracle.Cache Key Value) = id := by funext raw key; rfl
  apply eq_of_expect_eq
  intro test
  simp only [ResidualOracle.completion,expect_map,hf]
  rw [← uniform_pi]
  rfl

variable {p c ell t a s : Nat} (base : Primitive (p+1) c)
  (source0 : First base ell t (p+a) s) (source1 : Second base ell t (p+a) s)

def bitEnc (pub : Bits p) (bit : Bool) (tape : Bits base.coins) : Bits c := base.run (Fin.append pub (fun _ : Fin 1 => bit)) tape
abbrev queries := Frontend.publicCalls source0.program+Frontend.publicCalls source1.program

noncomputable def collect (fallback : InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t))
    (pub : Bits p) (core : Fin ell → Bits c) : FiniteRealLaw (ListCPA.Queries (Bits ell) (queries base source0 source1)) :=
  ConcreteCollector.collector (uniform (Bits a)) (uniform (InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)))
    (uniform (ResponseHeader.Header t)) (FrontendCodec.wordEncrypt base pub) fallback
    (fun ctx => Frontend.first source0 (Fin.append pub ctx))
    (fun ctx => Frontend.second source1 (Fin.append pub ctx)) core

theorem collect_membership_expect (fallback : InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t))
    (pub : Bits p) (core : Fin ell → Bits c) (target : Bits ell) (test : Bool → ℝ) :
    (collect base source0 source1 fallback pub core).expect (fun listed => test (decide (ListCPA.Contains listed target))) =
      (uniform (Bits a)).expect (fun ctx => (uniform (ResponseHeader.Header t)).expect fun header =>
        ((QueryController.primitive base source0 source1).law
          (QueryController.input base target pub (Fin.append pub ctx) (ConcreteCollector.packet core header))).expect
          (fun out => test (out 0))) := by
  rw [collect,ConcreteCollector.collector_full_function_law]
  simp only [expect_bind,expect_map,completion_uniform_empty]
  apply expect_congr
  intro ctx
  apply expect_congr
  intro header
  rw [QueryController.primitive_law]
  simp only [expect_map]
  apply expect_congr
  intro full
  rw [← Frontend.fixedTable_refinement]
  have hlen := TwoStageLazy.two_stage_query_list_length (FrontendCodec.wordEncrypt base pub) (InteractionLazy.oracles full)
    (ConcreteCollector.packet core header) (Frontend.first source0 (Fin.append pub ctx)) (Frontend.second source1 (Fin.append pub ctx))
  rw [ConcreteCollector.padded_hit_iff _ hlen]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]

theorem fake_oracle (fallback : InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t))
    (pub : Bits p) (j : Fin ell) (left right : Bits ell) (challenge : Bits c) (tapes : Fin ell → Bits base.coins) :
    (ListHybrid.pairExperiment (uniform (Bits base.coins)) (bitEnc base) (collect base source0 source1 fallback) pub left right).oracleCiphertext
      left right j challenge tapes = WordHybrid.fake base pub j left right challenge tapes := by
  funext i
  have he : i.val = j.val ↔ i = j := Fin.ext_iff.symm
  simp only [OrientedSampler.Experiment.oracleCiphertext,WordHybrid.fake,he,ListHybrid.pairExperiment,bitEnc,WordHybrid.payload]
  rfl

theorem slotBit {length : Nat} (payload : Bits length) (j : Fin length) : OrientedSampler.Experiment.slotBit payload j = payload j := by
  simp [OrientedSampler.Experiment.slotBit,j.isLt]

theorem model_fixedResponse (fallback : InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t))
    (pub : Bits p) (j : Fin ell) (challenge : Bits c) :
    (ResponseDistribution.model base source0 source1 j pub challenge).map (fun out => out (0 : Fin 1)) =
      ListHybrid.fixedResponse (uniform (Bits base.coins)) (bitEnc base) (collect base source0 source1 fallback) j pub challenge := by
  apply eq_of_expect_eq
  intro test
  simp only [ResponseDistribution.model,ListHybrid.fixedResponse,expect_map,expect_bind]
  apply expect_congr
  intro left
  apply expect_congr
  intro right
  have hf : (ListHybrid.pairExperiment (uniform (Bits base.coins)) (bitEnc base) (collect base source0 source1 fallback) pub left right).oracleCiphertext
      left right j challenge = WordHybrid.fake base pub j left right challenge := by
    funext tapes
    exact fake_oracle base source0 source1 fallback pub j left right challenge tapes
  simp only [OrientedSampler.Experiment.oracleLaw,expect_map,expect_joint]
  rw [hf]
  simp only [ListHybrid.pairExperiment,OrientedSampler.Experiment.fairBit,slotBit,expect_map]
  simp only [iid]
  rw [← uniform_pi]
  simp_rw [expect_comm (uniform (ResponseHeader.Header t)) (uniform (Fin ell → Bits base.coins))]
  rw [expect_comm (uniform (Bits a)) (uniform (Fin ell → Bits base.coins))]
  apply expect_congr
  intro tapes
  exact (collect_membership_expect base source0 source1 fallback pub
    (WordHybrid.fake base pub j left right challenge tapes) left
    (fun decoded => (uniform Bool).expect (fun fair => test (OrientedSampler.Experiment.orient (left j) (right j) decoded fair)))).symm

/-- The actual primitive's external interface is PK and one ciphertext;
its output law is precisely the prior fixed-coordinate response kernel.
-/
theorem primitive_fixedResponse (fallback : InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t))
    (pub : Bits p) (j : Fin ell) (challenge : Bits c) :
    ((ResponseCircuit.primitive base source0 source1 j).law (Fin.append pub challenge)).map (fun out => out (0 : Fin 1)) =
      ListHybrid.fixedResponse (uniform (Bits base.coins)) (bitEnc base) (collect base source0 source1 fallback) j pub challenge := by
  rw [ResponseDistribution.primitive_law,model_fixedResponse]

end NuSeal.NativeCCA.ResponseAlignment
