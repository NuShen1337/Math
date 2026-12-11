import Theoretical.CCA2.Sampling.NativeCCASamplingAgreement

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! Pathwise connection from the complete physical lazy cache compiler to
the existing Interaction word experiment, with all public seed occurrences
and arbitrary continuations. No oracle-equivalence hypothesis is assumed.
-/
namespace NuSeal.NativeCCA.SamplingAgreement
open EncodedOracleDAG ClassicalOracleBackend PublicOracleWiring SamplingModel SamplingLazy

def sourceChallenge {p c ell t : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t) :
    Option (FrontendCodec.Cipher ell c t) := if ctx.phase then some (FrontendCodec.wordCipher ctx.challenge) else none

def sourceRun {p c ell t n w q : Nat} {base : Primitive (p+1) c}
    (ctx : Context base ell t) (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t))
    (program : Program (Frontend.Sig base ell t) n w) (input : Bits n) (rows : Rows base ell t q) :=
  Frontend.run (InteractionLazy.oracles full)
    (Interaction.tableOracle (FrontendCodec.wordEncrypt base ctx.pub) (InteractionLazy.oracles full) (sourceChallenge ctx))
    program input (seeds rows)

theorem seeds_updated {p c ell t q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t))
    (rows : Rows base ell t q) (e : Bool) (seed : Bits ell) :
    seeds (updated ctx full rows e seed) = if e then seed::seeds rows else seeds rows := by
  exact seeds_record rows e seed _

theorem encode_none : TableLogic.encodeReply none = (fun _ : Fin 2 => false) := by
  funext i
  fin_cases i <;> rfl

theorem finish_branch {A B Out : Type*} (finish : A → B → Out) (e : Bool) (yes no : A × B) :
    finish (if e then yes else no).1 (if e then yes else no).2 =
      if e then finish yes.1 yes.2 else finish no.1 no.2 := by cases e <;> rfl

theorem compile_result {p c ell t n w q b : Nat} {Out : Type*} {base : Primitive (p+1) c}
    (ctx : Context base ell t) (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t))
    (program : Program (Frontend.Sig base ell t) n w) (input : Bits n) (rows : Rows base ell t q)
    (hrows : FrontendCache.RowsAgree base ctx.pub full rows)
    (next : Bits w → Rows base ell t (q+program.calls) → Tree base ell t Out b)
    (finish : Bits w → List (Bits ell) → Out)
    (hnext : ∀ wires after, FrontendCache.RowsAgree base ctx.pub full after →
      (ResidualOracle.runFunction (fun _ _ => false) (next wires after)
        (SamplingLayout.cache base after) (FrontendCache.packet base full)).1 = finish wires (seeds after)) :
    (ResidualOracle.runFunction (fun _ _ => false) (SamplingLazy.compile ctx program input rows next)
      (SamplingLayout.cache base rows) (FrontendCache.packet base full)).1 =
      finish (sourceRun ctx full program input rows).1 (sourceRun ctx full program input rows).2 := by
  induction program generalizing b with
  | inputs =>
    simpa only [SamplingLazy.compile,TwoStageLazy.run_cast,sourceRun,Frontend.run] using hnext input rows hrows
  | const prev bit ih =>
    simp only [SamplingLazy.compile,sourceRun,Frontend.run]
    exact ih (fun wires cache => next (appendBit wires bit) cache)
      (fun wires history => finish (appendBit wires bit) history) (fun wires cache hc => hnext _ cache hc)
  | nand prev left right ih =>
    simp only [SamplingLazy.compile,sourceRun,Frontend.run]
    exact ih (fun wires cache => next (appendBit wires (!(wires left && wires right))) cache)
      (fun wires history => finish (appendBit wires (!(wires left && wires right))) history) (fun wires cache hc => hnext _ cache hc)
  | oracle prev op args enable ih =>
    cases op with
    | inl op =>
      simp only [SamplingLazy.compile,TwoStageLazy.run_cast]
      have h := ih
        (fun wires cache => publicTree ctx op (wires enable) (wires ∘ args) cache
          (fun reply after => next (Fin.append wires reply) after))
        (fun wires history => if wires enable then
          finish (Fin.append wires (Frontend.publicReply base op
            (Interaction.answer (InteractionLazy.oracles full) (Frontend.request op (wires ∘ args)))))
            ((Frontend.request op (wires ∘ args)).seed::history)
          else finish (Fin.append wires (fun _ => false)) history) ?_
      · simpa only [sourceRun,Frontend.run,finish_branch] using h
      · intro wires cache hc
        rw [publicTree_function ctx full op (wires enable) (wires ∘ args) cache hc]
        rw [hnext _ _ (updated_agrees ctx full cache hc (wires enable) (Frontend.querySeed op (wires ∘ args))),seeds_updated]
        cases wires enable <;> simp only [Bool.false_eq_true,↓reduceIte,Frontend.request_seed]
        rfl
    | inr unused =>
      simp only [SamplingLazy.compile]
      have h := ih
        (fun wires cache => next (Fin.append wires (TableLogic.encodeReply (TableLogic.decrypt (wires enable) ctx.phase ctx.challenge
          (TableLogic.decodeCipher (wires ∘ args)) (List.ofFn (fun i => CachedRowFactory.tableRow base (cache i).1 (cache i).2.2)).reverse)))
          (CacheTransition.appendRows cache (FiveDomainCircuit.blankRow base ell t)))
        (fun wires history => if wires enable then
          finish (Fin.append wires (TableLogic.encodeReply (Interaction.tableOracle (FrontendCodec.wordEncrypt base ctx.pub)
            (InteractionLazy.oracles full) (sourceChallenge ctx) history (FrontendCodec.decodeCipher (wires ∘ args))))) history
          else finish (Fin.append wires (fun _ => false)) history) ?_
      · simpa only [sourceRun,Frontend.run,finish_branch] using h
      · intro wires cache hc
        rw [← SamplingLayout.cache_blank base cache]
        rw [hnext _ _ (FrontendCache.blank_agrees base ctx.pub full cache hc),seeds_blank,
          decrypt_reply ctx full cache hc (wires enable) (wires ∘ args)]
        cases wires enable <;> simp only [Bool.false_eq_true,↓reduceIte,encode_none,sourceChallenge]
        rfl

end NuSeal.NativeCCA.SamplingAgreement
