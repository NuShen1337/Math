import Theoretical.CCA2.Sampling.NativeCCASamplingExecution

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! Agreement between the physical lazy packet cache and the fixed-function
word experiment. Occupied slots retain public query occurrences; inactive
and decryption-only slots do not enter the public history.
-/
namespace NuSeal.NativeCCA.SamplingAgreement
open EncodedOracleDAG ClassicalOracleBackend PublicOracleWiring SamplingModel SamplingLazy

def seeds {p c ell t q : Nat} {base : Primitive (p+1) c} (rows : Rows base ell t q) : List (Bits ell) :=
  (CacheHistory.visible (List.ofFn rows).reverse).map Prod.fst

theorem seeds_record {p c ell t q : Nat} {base : Primitive (p+1) c}
    (rows : Rows base ell t q) (e : Bool) (seed : Bits ell) (value : Bits (valueWidth base ell t)) :
    seeds (base := base) (CacheTransition.appendRows rows (e,seed,value)) =
      if e then seed::seeds rows else seeds rows := by
  simp only [seeds]
  rw [SamplingLayout.appended_history]
  cases e <;> simp [CacheHistory.visible]

theorem seeds_blank {p c ell t q : Nat} {base : Primitive (p+1) c} (rows : Rows base ell t q) :
    seeds (base := base) (CacheTransition.appendRows rows (FiveDomainCircuit.blankRow base ell t)) = seeds rows := by
  exact seeds_record rows false (fun _ => false) (fun _ => false)

theorem cache_agrees {p c ell t q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) (rows : Rows base ell t q)
    (hrows : FrontendCache.RowsAgree base ctx.pub full rows) :
    InteractionLazy.Agrees (SamplingLayout.cache base rows) (FrontendCache.packet base full) := by
  intro seed packet hc
  cases hl : SparseCache.lookup (CacheHistory.visible (List.ofFn rows).reverse) seed with
  | none => simp [SamplingLayout.cache,hl] at hc
  | some value =>
    have hh : ∀ row ∈ (List.ofFn rows).reverse, row.1 = true → row.2.2 = FrontendCache.value base ctx.pub full row.2.1 := by
      intro row hr
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hr)
      subst row
      exact hrows i
    have hv := PublicOracleRefinement.lookup_predicate (fun key v => v = FrontendCache.value base ctx.pub full key)
      (List.ofFn rows).reverse hh seed value hl
    simp only [SamplingLayout.cache,hl,Option.map_some,hv,FrontendCache.value,SamplingLayout.packet_value,
      Option.some.injEq] at hc
    exact hc.symm

def updated {p c ell t q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t))
    (rows : Rows base ell t q) (e : Bool) (seed : Bits ell) : Rows base ell t (q+1) :=
  CacheTransition.appendRows rows (e,seed,if e then FrontendCache.value base ctx.pub full seed else fun _ => false)

theorem updated_agrees {p c ell t q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) (rows : Rows base ell t q)
    (hrows : FrontendCache.RowsAgree base ctx.pub full rows) (e : Bool) (seed : Bits ell) :
    FrontendCache.RowsAgree base ctx.pub full (updated ctx full rows e seed) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [updated,CacheTransition.appendRows,Fin.lastCases_last]
    intro he
    subst e
    rfl
  · simpa only [updated,CacheTransition.appendRows,Fin.lastCases_castSucc] using hrows j

theorem updated_cache {p c ell t q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) (rows : Rows base ell t q)
    (e : Bool) (seed : Bits ell) :
    SamplingLayout.cache base (updated ctx full rows e seed) =
      if e then Function.update (SamplingLayout.cache base rows) seed (some (FrontendCache.packet base full seed))
      else SamplingLayout.cache base rows := by
  cases e <;> simp only [updated,SamplingLayout.cache_record,Bool.false_eq_true,↓reduceIte,
    FrontendCache.value,SamplingLayout.packet_value]

theorem value_projection {p c ell t q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) (rows : Rows base ell t q)
    (hrows : FrontendCache.RowsAgree base ctx.pub full rows) (op : Domain) (seed : Bits ell) (masked : Bool) :
    PublicOracleCircuit.projection base op masked (FrontendCache.value base ctx.pub full seed) =
      Frontend.publicReply base op (Interaction.answer (InteractionLazy.oracles full)
        (PublicOracleRefinement.request op seed masked)) := by
  have h := FrontendCache.public_reply base ctx.pub full op seed masked rows hrows
  rw [FrontendCache.selected_agrees base ctx.pub full seed rows hrows] at h
  exact h

theorem publicTree_function {p c ell t q b : Nat} {Out : Type*} {base : Primitive (p+1) c}
    (ctx : Context base ell t) (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t))
    (op : Domain) (e : Bool) (args : Bits (arity ell op)) (rows : Rows base ell t q)
    (hrows : FrontendCache.RowsAgree base ctx.pub full rows)
    (next : Bits (replyWidth (ell*base.coins) t op) → Rows base ell t (q+1) → Tree base ell t Out b) :
    ResidualOracle.runFunction (fun _ _ => false) (publicTree ctx op e args rows next)
      (SamplingLayout.cache base rows) (FrontendCache.packet base full) =
      ResidualOracle.runFunction (fun _ _ => false)
        (next (if e then Frontend.publicReply base op (Interaction.answer (InteractionLazy.oracles full) (Frontend.request op args))
          else fun _ => false) (updated ctx full rows e (Frontend.querySeed op args)))
        (SamplingLayout.cache base (updated ctx full rows e (Frontend.querySeed op args))) (FrontendCache.packet base full) := by
  cases e with
  | false => simp only [publicTree,updated,Bool.false_eq_true,↓reduceIte,
      TwoStageLazy.run_cast,TwoStageLazy.run_padLeft,SamplingLayout.cache_record]
  | true =>
    have ha := cache_agrees ctx full rows hrows
    cases hc : SamplingLayout.cache base rows (Frontend.querySeed op args) with
    | some packet =>
      have hp := ha _ packet hc
      subst packet
      have hu : Function.update (SamplingLayout.cache base rows) (Frontend.querySeed op args)
          (some (FrontendCache.packet base full (Frontend.querySeed op args))) = SamplingLayout.cache base rows := by
        rw [← hc,Function.update_eq_self]
      simp only [publicTree,updated_cache,↓reduceIte,ResidualOracle.runFunction,hc,hu]
      rw [← FrontendCache.value,value_projection ctx full rows hrows]
      rfl
    | none =>
      simp only [publicTree,updated_cache,↓reduceIte,ResidualOracle.runFunction,hc,LazyOracle.mark,Bool.false_or]
      rw [← FrontendCache.value,value_projection ctx full rows hrows]
      rfl

theorem decrypt_reply {p c ell t q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (full : Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) (rows : Rows base ell t q)
    (hrows : FrontendCache.RowsAgree base ctx.pub full rows) (e : Bool)
    (args : Bits (TableLogic.cipherWidth (ell*c) t)) :
    TableLogic.decrypt e ctx.phase ctx.challenge (TableLogic.decodeCipher args)
      (List.ofFn (fun i => CachedRowFactory.tableRow base (rows i).1 (rows i).2.2)).reverse =
      if e then Interaction.tableOracle (FrontendCodec.wordEncrypt base ctx.pub) (InteractionLazy.oracles full)
        (if ctx.phase then some (FrontendCodec.wordCipher ctx.challenge) else none)
        (seeds rows) (FrontendCodec.decodeCipher args) else none := by
  have hh : ∀ row ∈ (List.ofFn rows).reverse, row.1 = true → row.2.2 = FrontendCache.value base ctx.pub full row.2.1 := by
    intro row hr
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hr)
    subst row
    exact hrows i
  have hm : (List.ofFn (fun i => CachedRowFactory.tableRow base (rows i).1 (rows i).2.2)).reverse =
      ((List.ofFn rows).reverse).map (fun row => CachedRowFactory.tableRow base row.1 row.2.2) := by
    rw [List.map_reverse,List.map_ofFn]
    rfl
  have h := FrontendCache.decrypt_history base ctx.pub full (List.ofFn rows).reverse hh e ctx.phase
    (FrontendCodec.wordCipher ctx.challenge) (FrontendCodec.decodeCipher args)
  simpa only [FrontendCodec.decodeCipher,FrontendCodec.flat_word,← hm,seeds] using h

end NuSeal.NativeCCA.SamplingAgreement
