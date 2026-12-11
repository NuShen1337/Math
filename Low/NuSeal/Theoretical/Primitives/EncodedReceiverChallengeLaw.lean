import Theoretical.Circuits.EncodedReceiverChallengeCircuit

/-! Exact complete challenge laws of the actual context and receiver controller.
No independence between the public fields and private witness is postulated. -/
noncomputable section
namespace NuSeal.EncodedReceiverChallenge
open EncodedOracleDAG FiniteRealLaw

variable {pubWidth length keyWidth : Nat} {ctxSig testSig : Signature}
  {RT ST V : Type*} [Fintype RT] [Nonempty RT]
  (outer : TwoMessageOT RT ST (Bits keyWidth) V)

/-- Actual fresh coordinate laws, conditional only on the already sampled context. -/
theorem freshKeys_law (j : Fin length) (challenge : Bits keyWidth)
    (c : Bits pubWidth × Bits length) :
    (freshKeys pubWidth length keyWidth j).eval (receiverSemantics outer)
      (workInput pubWidth length keyWidth challenge c) =
      (ProductHybrid.law (uniform RT) (fun i =>
        outer.first (ReceiverHybrids.Experiment.choices j.val c.2 i))).map Circuit.flattenBundle := by
  rw [freshKeys,Circuit.eval_bundleCount]
  simp only [firstSlot_eval]
  rw [← independent_map]
  rfl

def context (C : Circuit ctxSig 0 (pubWidth+length)) (ctxSem : Semantics ctxSig) :
    FiniteRealLaw (Bits pubWidth × Bits length) :=
  (C.eval ctxSem Fin.elim0).map decodeContext

/-- The hybrid experiment is induced by this actual context-producing circuit. -/
def experiment (C : Circuit ctxSig 0 (pubWidth+length)) (ctxSem : Semantics ctxSig) :
    ReceiverHybrids.Experiment length (Bits pubWidth) RT (Bits keyWidth) :=
  ⟨context C ctxSem,uniform RT,outer.first⟩

set_option backward.isDefEq.respectTransparency false in
theorem withContext_law (C : Circuit ctxSig 0 (pubWidth+length)) (ctxSem : Semantics ctxSig)
    (challenge : Bits keyWidth) :
    (withContext pubWidth length keyWidth C).eval (sumSemantics ctxSem (receiverSemantics outer))
      challenge = (context C ctxSem).map (workInput pubWidth length keyWidth challenge) := by
  simp only [withContext,Circuit.eval_keepInput,Circuit.eval_relabel,Circuit.eval_inl,
    leftSemantics_sum,context,law_map_map,workInput,encodeContext_decode]
  congr 2
  funext i
  exact Fin.elim0 i

set_option backward.isDefEq.respectTransparency false in
theorem generate_law (C : Circuit ctxSig 0 (pubWidth+length)) (ctxSem : Semantics ctxSig)
    (j : Fin length) (challenge : Bits keyWidth) :
    (generate pubWidth length keyWidth C j).eval (sumSemantics ctxSem (receiverSemantics outer))
      challenge = (context C ctxSem).bind (fun c =>
        (ProductHybrid.law (uniform RT) (fun i =>
          outer.first (ReceiverHybrids.Experiment.choices j.val c.2 i))).map
            (fun keys => encodePublic (c.1,insertChallenge length keyWidth j c.2 challenge keys))) := by
  simp only [generate,Circuit.eval_comp,withContext_law,Circuit.eval_keepInput,
    Circuit.eval_inr,rightSemantics_sum,Circuit.eval_ofNand]
  apply eq_of_expect_eq
  intro test
  simp only [expect_bind,expect_map,expect_pure,freshKeys_law,selection_eval]

/-- T's only argument is its public prefix and key array. -/
def publicTest (T : Circuit testSig (pubWidth+length*keyWidth) 1) (testSem : Semantics testSig) :
    Test (Bits pubWidth × (Fin length → Bits keyWidth)) :=
  fun p => (T.eval testSem (encodePublic p)).map (fun out => out 0)

/-- Both witness cases, all context correlations, and the final randomized T
are exactly the semantic receiver-hybrid challenge test. -/
theorem circuit_challengeTest (C : Circuit ctxSig 0 (pubWidth+length)) (ctxSem : Semantics ctxSig)
    (j : Fin length) (T : Circuit testSig (pubWidth+length*keyWidth) 1)
    (testSem : Semantics testSig) (challenge : Bits keyWidth) :
    ((circuit pubWidth length keyWidth C j T).eval
      (sumSemantics (sumSemantics ctxSem (receiverSemantics outer)) testSem) challenge).map
        (fun out => out 0) =
      (experiment outer C ctxSem).challengeTest j (publicTest T testSem) challenge := by
  simp only [circuit,Circuit.eval_comp,Circuit.eval_inl,Circuit.eval_inr,
    leftSemantics_sum,rightSemantics_sum,generate_law]
  apply eq_of_expect_eq
  intro test
  simp only [expect_map,expect_bind,experiment,ReceiverHybrids.Experiment.challengeTest]
  apply expect_congr
  intro c
  cases h : c.2 j with
  | false =>
      simp only [Bool.false_eq_true,ite_false,insertChallenge,h,
        ProductHybrid.law,expect_map,expect_bind,publicTest]
      rfl
  | true =>
      simp only [ite_true,insertChallenge,h,
        ProductHybrid.challengeTest,ProductHybrid.law,expect_map,expect_bind,publicTest]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- Refinement of a separately encoded original context and public test. The
premises concern exact laws of actual supplied circuits, never efficiency. -/
theorem circuit_refines {Pub : Type*} [Fintype Pub]
    (C : Circuit ctxSig 0 (pubWidth+length)) (ctxSem : Semantics ctxSig)
    (originalContext : FiniteRealLaw (Pub × Bits length)) (encodePub : Pub → Bits pubWidth)
    (hC : C.eval ctxSem Fin.elim0 = originalContext.map
      (fun c => encodeContext (encodePub c.1,c.2)))
    (j : Fin length) (T : Circuit testSig (pubWidth+length*keyWidth) 1)
    (testSem : Semantics testSig) (test : Test (Pub × (Fin length → Bits keyWidth)))
    (hT : ∀ p, (T.eval testSem (encodePublic (encodePub p.1,p.2))).map (fun out => out 0) = test p)
    (challenge : Bits keyWidth) :
    ((circuit pubWidth length keyWidth C j T).eval
      (sumSemantics (sumSemantics ctxSem (receiverSemantics outer)) testSem) challenge).map
        (fun out => out 0) =
      (ReceiverHybrids.Experiment.mk originalContext (uniform RT) outer.first).challengeTest j test
        challenge := by
  rw [circuit_challengeTest]
  unfold experiment context
  rw [hC]
  apply eq_of_expect_eq
  intro f
  simp only [ReceiverHybrids.Experiment.challengeTest,expect_bind,expect_map,decodeContext_encode]
  apply expect_congr
  intro c
  cases h : c.2 j with
  | false =>
      simp only [Bool.false_eq_true,ite_false,ProductHybrid.law,expect_bind,expect_map,publicTest]
      apply expect_congr
      intro tapes
      have ht := congrArg (fun law => law.expect f)
        (hT (c.1,ProductHybrid.vector (fun i =>
          outer.first (ReceiverHybrids.Experiment.choices j.val c.2 i)) tapes))
      rw [expect_map] at ht
      exact ht
  | true =>
      simp only [ite_true,ProductHybrid.challengeTest,expect_bind,publicTest]
      apply expect_congr
      intro tapes
      exact congrArg (fun law => law.expect f)
        (hT (c.1,Function.update (ProductHybrid.vector (fun i =>
          outer.first (ReceiverHybrids.Experiment.choices j.val c.2 i)) tapes) j challenge))

end NuSeal.EncodedReceiverChallenge
