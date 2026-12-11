import Theoretical.CCA2.Sampling.NativeCCASamplingLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! Persistent native cache slots across both adversary stages. The first
stage has a zero placeholder and no challenge input; after it finishes,
stage two gets the retained adversary state and complete supplied challenge.
Its private cache starts at the exact final physical slot count of stage one.
-/
namespace NuSeal.NativeCCA.SamplingTwoStage
open EncodedOracleDAG ClassicalOracleBackend PublicOracleWiring FiniteRealLaw
open SamplingModel SamplingLazy SamplingAgreement SamplingLaw

def preContext {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) (pub : Bits p) : Context base ell t :=
  ⟨pub,false,TableLogic.decodeCipher (fun _ => false)⟩
def postContext {p c ell t : Nat} (base : Primitive (p+1) c) (pub : Bits p)
    (challenge : FrontendCodec.Cipher ell c t) : Context base ell t := ⟨pub,true,FrontendCodec.flatCipher challenge⟩

abbrev First {p c : Nat} (base : Primitive (p+1) c) (ell t n s : Nat) :=
  Circuit (Frontend.Sig base ell t) n (2+s)
abbrev Second {p c : Nat} (base : Primitive (p+1) c) (ell t n s : Nat) :=
  Circuit (Frontend.Sig base ell t) (n+(s+TableLogic.cipherWidth (ell*c) t)) 1

def afterInput {p c ell t n s : Nat} {base : Primitive (p+1) c} (source0 : First base ell t n s)
    (input : Bits n) (challenge : FrontendCodec.Cipher ell c t) (wires : Bits source0.wires) :
    Bits (n+(s+TableLogic.cipherWidth (ell*c) t)) :=
  Frontend.secondInput input (Frontend.readFirst (wires ∘ source0.output)).2 challenge

abbrev count0 {p c ell t n s : Nat} {base : Primitive (p+1) c} (source0 : First base ell t n s) := 0+source0.program.calls
abbrev coins0 {p c ell t n s : Nat} {base : Primitive (p+1) c} (source0 : First base ell t n s) :=
  StatefulBackend.coins (SamplingLayout.implementation base ell t 0) source0.program
abbrev coins1 {p c ell t n s : Nat} {base : Primitive (p+1) c} (source0 : First base ell t n s) (source1 : Second base ell t n s) :=
  StatefulBackend.coins (SamplingLayout.implementation base ell t (count0 source0)) source1.program

def run {p c ell t n s : Nat} {base : Primitive (p+1) c} (pub : Bits p) (source0 : First base ell t n s)
    (source1 : Second base ell t n s) (input : Bits n) (challenge : FrontendCodec.Cipher ell c t)
    (tape : Bits (coins0 source0+coins1 source0 source1)) :
    Bool × Bits (FiveDomainWiring.stateWidth base ell t (count0 source0+source1.program.calls)) :=
  let pre := StatefulBackend.run (SamplingLayout.implementation base ell t 0) source0.program input
    (state (preContext base ell t pub) (emptyRows base ell t)) (fun i => tape (i.castAdd (coins1 source0 source1)))
  let post := StatefulBackend.run (SamplingLayout.implementation base ell t (count0 source0)) source1.program
    (afterInput source0 input challenge pre.1) (state (postContext base pub challenge) (readRows base pre.2))
    (fun i => tape (i.natAdd (coins0 source0)))
  ((post.1 ∘ source1.output) (0 : Fin 1),post.2)

noncomputable def model {p c ell t n s : Nat} {base : Primitive (p+1) c} (pub : Bits p) (source0 : First base ell t n s)
    (source1 : Second base ell t n s) (input : Bits n) (challenge : FrontendCodec.Cipher ell c t) :
    FiniteRealLaw (Bool × Rows base ell t (count0 source0+source1.program.calls)) :=
  (eval (preContext base ell t pub) source0.program input (emptyRows base ell t)).bind fun pre =>
    (eval (postContext base pub challenge) source1.program (afterInput source0 input challenge pre.1) pre.2).map
      (fun post => ((post.1 ∘ source1.output) (0 : Fin 1),post.2))

/-- One complete fair tape, split at the fixed program boundary, has the
whole two-stage physical law including all encoded final cache rows.
-/
theorem run_law {p c ell t n s : Nat} {base : Primitive (p+1) c} (pub : Bits p) (source0 : First base ell t n s)
    (source1 : Second base ell t n s) (input : Bits n) (challenge : FrontendCodec.Cipher ell c t) :
    (uniform (Bits (coins0 source0+coins1 source0 source1))).map (run pub source0 source1 input challenge) =
      (model pub source0 source1 input challenge).map (fun out => (out.1,state (postContext base pub challenge) out.2)) := by
  apply eq_of_expect_eq
  intro test
  rw [expect_map,expect_uniform_append]
  simp only [run,Fin.append_left,Fin.append_right]
  let continuation : Bits source0.wires × Bits (FiveDomainWiring.stateWidth base ell t (count0 source0)) → ℝ :=
    fun pre => (uniform (Bits (coins1 source0 source1))).expect fun tape =>
    let post := StatefulBackend.run (SamplingLayout.implementation base ell t (count0 source0)) source1.program
      (afterInput source0 input challenge pre.1) (state (postContext base pub challenge) (readRows base pre.2)) tape
    test ((post.1 ∘ source1.output) (0 : Fin 1),post.2)
  have h0 := congrArg (fun law => law.expect continuation)
    (complete_native_tape_law (preContext base ell t pub) source0.program input (emptyRows base ell t))
  simp only [expect_map,continuation,read_state] at h0
  rw [h0]
  simp only [model,expect_map,expect_bind]
  apply expect_congr
  intro pre
  have h1 := congrArg (fun law => law.expect (fun post => test ((post.1 ∘ source1.output) (0 : Fin 1),post.2)))
    (complete_native_tape_law (postContext base pub challenge) source1.program
      (afterInput source0 input challenge pre.1) pre.2)
  simpa only [expect_map] using h1

def tree {p c ell t n s : Nat} {Out : Type*} {base : Primitive (p+1) c} (pub : Bits p) (source0 : First base ell t n s)
    (source1 : Second base ell t n s) (input : Bits n) (challenge : FrontendCodec.Cipher ell c t)
    (finish : Bool → List (Bits ell) → Out) :
    Tree base ell t Out (Frontend.publicCalls source0.program+Frontend.publicCalls source1.program) :=
  SamplingLazy.compile (preContext base ell t pub) source0.program input (emptyRows base ell t) (fun wires rows =>
    SamplingLazy.compile (postContext base pub challenge) source1.program (afterInput source0 input challenge wires) rows
      (fun post after => .done (finish ((post ∘ source1.output) (0 : Fin 1)) (seeds after))) (b := 0))

theorem model_lazy_expect {p c ell t n s : Nat} {Out : Type*} [Fintype Out] {base : Primitive (p+1) c}
    (pub : Bits p) (source0 : First base ell t n s) (source1 : Second base ell t n s) (input : Bits n)
    (challenge : FrontendCodec.Cipher ell c t) (finish : Bool → List (Bits ell) → Out) (test : Out → ℝ) :
    (model pub source0 source1 input challenge).expect (fun out => test (finish out.1 (seeds out.2))) =
      (LazyOracle.run (fun _ => uniform (Packet base ell t)) (fun _ _ => false)
        (tree pub source0 source1 input challenge finish) LazyOracle.empty).expect (fun out => test out.1) := by
  have hv : PublicOracleRefinement.ValidRows base pub (emptyRows base ell t) := by intro i; exact Fin.elim0 i
  let next := fun wires (rows : Rows base ell t (count0 source0)) =>
    SamplingLazy.compile (postContext base pub challenge) source1.program (afterInput source0 input challenge wires) rows
      (fun post after => LazyOracle.Tree.done (finish ((post ∘ source1.output) (0 : Fin 1)) (seeds after))) (b := 0)
  calc
    _ = (eval (preContext base ell t pub) source0.program input (emptyRows base ell t)).expect (fun pre =>
        (LazyOracle.run (fun _ => uniform (Packet base ell t)) (fun _ _ => false)
          (next pre.1 pre.2) (SamplingLayout.cache base pre.2)).expect (fun out => test out.1)) := by
      simp only [model,expect_bind,expect_map]
      apply eval_expect_congr_valid (preContext base ell t pub) source0.program input (emptyRows base ell t) hv
      intro pre hp
      have h := compile_expect (postContext base pub challenge) source1.program
        (afterInput source0 input challenge pre.1) pre.2 hp
        (fun post after => LazyOracle.Tree.done (finish ((post ∘ source1.output) (0 : Fin 1)) (seeds after)))
        (fun out => test out.1) (b := 0)
      simpa only [LazyOracle.run,expect_pure,next] using h
    _ = _ := by
      have h := compile_expect (preContext base ell t pub) source0.program input (emptyRows base ell t) hv next
        (fun out => test out.1)
      simpa only [tree,next,empty_cache] using h

theorem tree_result {p c ell t n s : Nat} {Out : Type*} {base : Primitive (p+1) c}
    (pub : Bits p) (source0 : First base ell t n s) (source1 : Second base ell t n s) (input : Bits n)
    (challenge : FrontendCodec.Cipher ell c t) (finish : Bool → List (Bits ell) → Out)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) :
    (ResidualOracle.runFunction (fun _ _ => false) (tree pub source0 source1 input challenge finish) LazyOracle.empty
      (FrontendCache.packet base full)).1 =
      finish (Frontend.fixedTable (FrontendCodec.wordEncrypt base pub) (InteractionLazy.oracles full) challenge source0 source1 input).1
        (Frontend.fixedTable (FrontendCodec.wordEncrypt base pub) (InteractionLazy.oracles full) challenge source0 source1 input).2 := by
  have ha : FrontendCache.RowsAgree base pub full (emptyRows base ell t) := by intro i; exact Fin.elim0 i
  have hs : seeds (emptyRows base ell t) = [] := by simp [seeds,emptyRows,CacheHistory.visible]
  let final := fun wires history =>
    let retained := Frontend.readFirst (wires ∘ source0.output)
    let post := Frontend.run (InteractionLazy.oracles full)
      (Interaction.tableOracle (FrontendCodec.wordEncrypt base pub) (InteractionLazy.oracles full) (some challenge))
      source1.program (Frontend.secondInput input retained.2 challenge) history
    finish ((post.1 ∘ source1.output) (0 : Fin 1)) post.2
  have h := SamplingAgreement.compile_result (preContext base ell t pub) full source0.program input (emptyRows base ell t) ha
    (fun wires rows => SamplingLazy.compile (postContext base pub challenge) source1.program
      (afterInput source0 input challenge wires) rows
      (fun post after => LazyOracle.Tree.done (finish ((post ∘ source1.output) (0 : Fin 1)) (seeds after))) (b := 0)) final ?_
  · simpa only [tree,empty_cache,sourceRun,sourceChallenge,preContext,Frontend.fixedTable,final,afterInput,hs,
      Bool.false_eq_true,↓reduceIte] using h
  · intro wires rows hr
    have h1 := SamplingAgreement.compile_result (postContext base pub challenge) full source1.program
      (afterInput source0 input challenge wires) rows hr
      (fun post after => LazyOracle.Tree.done (finish ((post ∘ source1.output) (0 : Fin 1)) (seeds after)))
      (fun post history => finish ((post ∘ source1.output) (0 : Fin 1)) history) (fun post after _ => rfl) (b := 0)
    simpa only [sourceRun,sourceChallenge,postContext,FrontendCodec.word_flat,final,afterInput,↓reduceIte] using h1

theorem complete_native_two_stage_observation_law {p c ell t n s : Nat} {Out : Type*} [Fintype Out]
    {base : Primitive (p+1) c} (pub : Bits p) (source0 : First base ell t n s) (source1 : Second base ell t n s)
    (input : Bits n) (challenge : FrontendCodec.Cipher ell c t) (finish : Bool → List (Bits ell) → Out) :
    (uniform (Bits (coins0 source0+coins1 source0 source1))).map (fun tape =>
      let out := run pub source0 source1 input challenge tape
      finish out.1 (seeds (readRows base out.2))) =
      (uniform (Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t))).map (fun full =>
        finish (Frontend.fixedTable (FrontendCodec.wordEncrypt base pub) (InteractionLazy.oracles full) challenge source0 source1 input).1
          (Frontend.fixedTable (FrontendCodec.wordEncrypt base pub) (InteractionLazy.oracles full) challenge source0 source1 input).2) := by
  apply eq_of_expect_eq
  intro test
  have hn := congrArg (fun law => law.expect (fun out => test (finish out.1 (seeds (readRows base out.2)))))
    (run_law pub source0 source1 input challenge)
  simp only [expect_map,read_state] at hn
  rw [expect_map,expect_map]
  calc
    _ = (model pub source0 source1 input challenge).expect (fun out => test (finish out.1 (seeds out.2))) := hn
    _ = (LazyOracle.run (fun _ => uniform (Packet base ell t)) (fun _ _ => false)
        (tree pub source0 source1 input challenge finish) LazyOracle.empty).expect (fun out => test out.1) :=
      model_lazy_expect pub source0 source1 input challenge finish test
    _ = (uniform (Bits ell → Packet base ell t)).expect (fun raw => test
        (ResidualOracle.runFunction (fun _ _ => false) (tree pub source0 source1 input challenge finish) LazyOracle.empty raw).1) := by
      have he := congrArg (fun law => law.expect (fun out => test out.1))
        (ResidualOracle.eager_lazy_output (uniform (Packet base ell t)) (fun _ _ => false)
          (tree pub source0 source1 input challenge finish) LazyOracle.empty)
      simpa only [expect_map,completion_empty] using he.symm
    _ = (uniform (Bits ell → Packet base ell t)).expect (fun raw => test (finish
        (Frontend.fixedTable (FrontendCodec.wordEncrypt base pub) (InteractionLazy.oracles ((functionEquiv base ell t) raw))
          challenge source0 source1 input).1
        (Frontend.fixedTable (FrontendCodec.wordEncrypt base pub) (InteractionLazy.oracles ((functionEquiv base ell t) raw))
          challenge source0 source1 input).2)) := by
      apply expect_congr
      intro raw
      have hp := tree_result pub source0 source1 input challenge finish ((functionEquiv base ell t) raw)
      rw [show FrontendCache.packet base ((functionEquiv base ell t) raw) = raw from (functionEquiv base ell t).left_inv raw] at hp
      rw [hp]
    _ = _ := by
      have hw := congrArg (fun law => law.expect (fun full => test (finish
        (Frontend.fixedTable (FrontendCodec.wordEncrypt base pub) (InteractionLazy.oracles full) challenge source0 source1 input).1
        (Frontend.fixedTable (FrontendCodec.wordEncrypt base pub) (InteractionLazy.oracles full) challenge source0 source1 input).2)))
        (uniform_word_functions base ell t)
      simpa only [expect_map] using hw

end NuSeal.NativeCCA.SamplingTwoStage
