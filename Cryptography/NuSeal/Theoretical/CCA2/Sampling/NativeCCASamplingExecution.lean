import Theoretical.CCA2.Sampling.NativeCCASamplingLazy

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! The complete source-wire execution, compiled into lazy packet queries,
has exactly the law of its actual NAND implementation and full fair tape.
This theorem allows arbitrary valid initial physical caches and continuations
that inspect every wire and physical row; the result is not only acceptance.
-/
namespace NuSeal.NativeCCA.SamplingLazy
open EncodedOracleDAG ClassicalOracleBackend PublicOracleWiring FiniteRealLaw SamplingModel

def compile {p c ell t n w q b : Nat} {Out : Type*} {base : Primitive (p+1) c}
    (ctx : Context base ell t) (program : Program (Frontend.Sig base ell t) n w) (input : Bits n)
    (rows : Rows base ell t q)
    (next : Bits w → Rows base ell t (q+program.calls) → Tree base ell t Out b) :
    Tree base ell t Out (Frontend.publicCalls program+b) :=
  match program with
  | .inputs _ => TwoStageLazy.castBudget (by simp [Frontend.publicCalls]) (next input rows)
  | .const prev bit => compile ctx prev input rows (fun wires cache => next (appendBit wires bit) cache)
  | .nand prev left right => compile ctx prev input rows (fun wires cache => next (appendBit wires (!(wires left && wires right))) cache)
  | .oracle prev (Sum.inl op) args enable =>
    TwoStageLazy.castBudget (by simp only [Frontend.publicCalls]; omega)
      (compile ctx prev input rows (fun wires cache =>
        publicTree ctx op (wires enable) (wires ∘ args) cache (fun reply updated => next (Fin.append wires reply) updated)))
  | .oracle prev (Sum.inr _) args enable =>
    compile ctx prev input rows (fun wires cache =>
      next (Fin.append wires (TableLogic.encodeReply (TableLogic.decrypt (wires enable) ctx.phase ctx.challenge
        (TableLogic.decodeCipher (wires ∘ args)) (List.ofFn (fun i => CachedRowFactory.tableRow base (cache i).1 (cache i).2.2)).reverse)))
        (CacheTransition.appendRows cache (FiveDomainCircuit.blankRow base ell t)))

theorem compile_expect {p c ell t n w q b : Nat} {Out : Type*} [Fintype Out] {base : Primitive (p+1) c}
    (ctx : Context base ell t) (program : Program (Frontend.Sig base ell t) n w) (input : Bits n)
    (rows : Rows base ell t q) (hrows : PublicOracleRefinement.ValidRows base ctx.pub rows)
    (next : Bits w → Rows base ell t (q+program.calls) → Tree base ell t Out b)
    (test : LazyOracle.Outcome (Bits ell) (Packet base ell t) Out → ℝ) :
    (eval ctx program input rows).expect (fun out =>
      (LazyOracle.run (fun _ => uniform (Packet base ell t)) (fun _ _ => false)
        (next out.1 out.2) (SamplingLayout.cache base out.2)).expect test) =
      (LazyOracle.run (fun _ => uniform (Packet base ell t)) (fun _ _ => false)
        (compile ctx program input rows next) (SamplingLayout.cache base rows)).expect test := by
  induction program generalizing b with
  | inputs => simp only [eval,expect_pure,compile,run_cast]
  | const prev bit ih =>
    simp only [eval,expect_map,compile]
    exact ih (fun wires cache => next (appendBit wires bit) cache)
  | nand prev left right ih =>
    simp only [eval,expect_map,compile]
    exact ih (fun wires cache => next (appendBit wires (!(wires left && wires right))) cache)
  | oracle prev op args enable ih =>
    cases op with
    | inl op =>
      simp only [compile,run_cast]
      rw [← ih]
      simp only [eval,expect_bind,expect_map]
      apply eval_expect_congr_valid ctx prev input rows hrows
      intro before hb
      exact publicTree_law ctx op (before.1 enable) (before.1 ∘ args) before.2 hb
        (fun reply updated => next (Fin.append before.1 reply) updated) test
    | inr unused =>
      simp only [compile]
      rw [← ih]
      simp only [eval,expect_bind,expect_map,step,expect_pure,SamplingLayout.cache_blank]

/-- Native full-tape output and complete encoded final private state equal
the lazy packet execution law. Arbitrary valid starting slots are retained.
The lazy tree's description size is not a claimed native resource bound.
-/
theorem complete_native_lazy_law {p c ell t n w q : Nat} {base : Primitive (p+1) c}
    (ctx : Context base ell t) (program : Program (Frontend.Sig base ell t) n w) (input : Bits n)
    (rows : Rows base ell t q) (hrows : PublicOracleRefinement.ValidRows base ctx.pub rows) :
    (uniform (Bits (StatefulBackend.coins (SamplingLayout.implementation base ell t q) program))).map
      (StatefulBackend.run (SamplingLayout.implementation base ell t q) program input (state ctx rows)) =
      (LazyOracle.run (fun _ => uniform (Packet base ell t)) (fun _ _ => false)
        (compile ctx program input rows (fun wires cache => .done (wires,state ctx cache)) (b := 0))
        (SamplingLayout.cache base rows)).map Prod.fst := by
  rw [complete_native_tape_law]
  apply eq_of_expect_eq
  intro test
  have h := compile_expect ctx program input rows hrows
    (fun wires cache => LazyOracle.Tree.done (wires,state ctx cache)) (fun out => test out.1) (b := 0)
  simpa only [expect_map,LazyOracle.run,expect_pure] using h

end NuSeal.NativeCCA.SamplingLazy
