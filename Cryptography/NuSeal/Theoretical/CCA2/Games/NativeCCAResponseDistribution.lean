import Theoretical.CCA2.Implementation.NativeCCAResponseCircuit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! Complete private fair-tape law of the actual CPA response. Every block,
including the unused selected-coordinate encryption tape and controller
synthesis bits, remains in the experiment; the law factors by bijections.
-/
namespace NuSeal.NativeCCA.ResponseDistribution
open EncodedOracleDAG ClassicalOracleBackend SamplingTwoStage FiniteRealLaw

variable {p c ell t a s : Nat} (base : Primitive (p+1) c)
  (source0 : First base ell t (p+a) s) (source1 : Second base ell t (p+a) s)

theorem expect_pack (test : Bits (ResponseWiring.coins base source0 source1) → ℝ) :
    (uniform (Bits (ResponseWiring.coins base source0 source1))).expect test =
      (uniform (Bits ell)).expect (fun left => (uniform (Bits ell)).expect fun right =>
        (uniform (Bits a)).expect fun ctx => (uniform (Bits (ResponseHeader.width t))).expect fun header =>
          (uniform (Bits (ell*base.coins))).expect fun enc =>
            (uniform (Bits (ResponseWiring.controllerCoins base source0 source1))).expect fun control =>
              (uniform (Bits 1)).expect fun fair => test (ResponseWiring.pack base source0 source1 left right ctx header enc control fair)) := by
  rw [expect_uniform_append]
  apply expect_congr
  intro left
  rw [expect_uniform_append]
  apply expect_congr
  intro right
  rw [expect_uniform_append]
  apply expect_congr
  intro ctx
  rw [expect_uniform_append]
  apply expect_congr
  intro header
  rw [expect_uniform_append]
  apply expect_congr
  intro enc
  rw [expect_uniform_append]
  rfl

def bitEquiv : Bool ≃ Bits 1 where
  toFun b := fun _ => b
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by funext i; exact congrArg x (Fin.eq_zero i).symm

theorem expect_header (test : Bits (ResponseHeader.width t) → ℝ) :
    (uniform (Bits (ResponseHeader.width t))).expect test =
      (uniform (ResponseHeader.Header t)).expect (fun h => test (ResponseHeader.encode h)) := by
  have h := congrArg (fun law => law.expect test) (uniform_map_equivalence (ResponseHeader.equivalence t))
  simp only [expect_map] at h
  change (uniform (ResponseHeader.Header t)).expect (fun h => test (ResponseHeader.encode h)) = _ at h
  exact h.symm

theorem expect_word (test : Bits (ell*base.coins) → ℝ) :
    (uniform (Bits (ell*base.coins))).expect test =
      (uniform (Fin ell → Bits base.coins)).expect (fun tapes => test (Circuit.flattenBundle tapes)) := by
  have h := congrArg (fun law => law.expect test) (uniform_map_equivalence (WordEncryption.flatEquiv ell base.coins))
  simp only [expect_map] at h
  change (uniform (Fin ell → Bits base.coins)).expect (fun tapes => test (Circuit.flattenBundle tapes)) = _ at h
  exact h.symm

theorem expect_bit (test : Bits 1 → ℝ) :
    (uniform (Bits 1)).expect test = (uniform Bool).expect (fun b => test (fun _ => b)) := by
  have h := congrArg (fun law => law.expect test) (uniform_map_equivalence bitEquiv)
  simp only [expect_map] at h
  change (uniform Bool).expect (fun b => test (fun _ => b)) = _ at h
  exact h.symm

noncomputable def model (j : Fin ell) (pub : Bits p) (challenge : Bits c) : FiniteRealLaw (Bits 1) :=
  (uniform (Bits ell)).bind fun left => (uniform (Bits ell)).bind fun right =>
    (uniform (Bits a)).bind fun ctx => (uniform (ResponseHeader.Header t)).bind fun header =>
      (uniform (Fin ell → Bits base.coins)).bind fun tapes =>
        ((QueryController.primitive base source0 source1).law
          (QueryController.input base left pub (Fin.append pub ctx)
            (ConcreteCollector.packet (WordHybrid.fake base pub j left right challenge tapes) header))).bind fun decoded =>
          (uniform Bool).map fun fair => fun _ : Fin 1 => OrientedSampler.Experiment.orient (left j) (right j) (decoded 0) fair

theorem primitive_law (j : Fin ell) (pub : Bits p) (challenge : Bits c) :
    (ResponseCircuit.primitive base source0 source1 j).law (Fin.append pub challenge) = model base source0 source1 j pub challenge := by
  apply eq_of_expect_eq
  intro test
  simp only [Primitive.law,expect_map,model,expect_bind]
  change (uniform (Bits (ResponseWiring.coins base source0 source1))).expect _ = _
  rw [expect_pack]
  apply expect_congr
  intro left
  apply expect_congr
  intro right
  apply expect_congr
  intro ctx
  rw [expect_header]
  apply expect_congr
  intro header
  rw [expect_word]
  apply expect_congr
  intro tapes
  apply expect_congr
  intro control
  rw [expect_bit]
  apply expect_congr
  intro fair
  rw [ResponseCircuit.primitive_run]

end NuSeal.NativeCCA.ResponseDistribution
