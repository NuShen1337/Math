import Theoretical.CCA2.Sampling.NativeCCASamplingModel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! Complete physical-cache execution versus adaptive lazy sampling. Each
query consumes at most one full packet; native hit and disabled-site blocks
remain in the native tape and disappear only through proved integration.
The continuation may observe all adversary wires and all trusted cache rows.
-/
namespace NuSeal.NativeCCA.SamplingLazy
open EncodedOracleDAG ClassicalOracleBackend PublicOracleWiring FiniteRealLaw SamplingModel

variable {Key Value Out : Type*} [Fintype Key] [DecidableEq Key] [Fintype Value] [Fintype Out]

theorem run_cast {a b : Nat} (h : a=b) (mu : FiniteRealLaw Value)
    (tree : LazyOracle.Tree Key Value Out a) (cache : LazyOracle.Cache Key Value) :
    LazyOracle.run (fun _ => mu) (fun _ _ => false) (TwoStageLazy.castBudget h tree) cache =
      LazyOracle.run (fun _ => mu) (fun _ _ => false) tree cache := by cases h; rfl

theorem run_pad {a : Nat} (extra : Nat) (mu : FiniteRealLaw Value)
    (tree : LazyOracle.Tree Key Value Out a) (cache : LazyOracle.Cache Key Value) :
    LazyOracle.run (fun _ => mu) (fun _ _ => false) (TwoStageLazy.padLeft extra tree) cache =
      LazyOracle.run (fun _ => mu) (fun _ _ => false) tree cache := by
  induction tree generalizing cache with
  | done result => rfl
  | query key next ih =>
    simp only [TwoStageLazy.padLeft,run_cast,LazyOracle.run]
    cases hc : cache key with
    | some value => exact ih value cache
    | none =>
      apply eq_of_expect_eq
      intro test
      simp only [expect_bind,expect_map]
      apply expect_congr
      intro value
      rw [ih]

end NuSeal.NativeCCA.SamplingLazy

namespace NuSeal.NativeCCA.SamplingModel
open EncodedOracleDAG ClassicalOracleBackend PublicOracleWiring FiniteRealLaw

theorem step_expect_congr_valid {p c ell t q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (op : FiveDomainWiring.Op) (e : Bool) (args : Bits (FiveDomainWiring.arity base ell t op))
    (rows : Rows base ell t q) (hrows : PublicOracleRefinement.ValidRows base ctx.pub rows)
    (f g : Bits (FiveDomainWiring.replyWidth base ell t op) × Rows base ell t (q+1) → ℝ)
    (hfg : ∀ out, PublicOracleRefinement.ValidRows base ctx.pub out.2 → f out = g out) :
    (step ctx op e args rows).expect f = (step ctx op e args rows).expect g := by
  cases op with
  | inl op =>
    simp only [step,expect_map]
    apply expect_congr
    intro packet
    apply hfg
    exact PublicOracleRefinement.recorded_valid base e ctx.pub _ rows hrows packet
  | inr unused =>
    simp only [step,expect_pure]
    apply hfg
    exact FiveDomainCircuit.blank_valid base ctx.pub rows hrows

theorem eval_expect_congr_valid {p c ell t n w q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (program : Program (Frontend.Sig base ell t) n w) (input : Bits n)
    (rows : Rows base ell t q) (hrows : PublicOracleRefinement.ValidRows base ctx.pub rows)
    (f g : Bits w × Rows base ell t (q+program.calls) → ℝ)
    (hfg : ∀ out, PublicOracleRefinement.ValidRows base ctx.pub out.2 → f out = g out) :
    (eval ctx program input rows).expect f = (eval ctx program input rows).expect g := by
  induction program with
  | inputs => simpa only [eval,expect_pure] using hfg (input,rows) hrows
  | const prev bit ih =>
    simp only [eval,expect_map]
    apply ih
    intro out ho
    exact hfg _ ho
  | nand prev left right ih =>
    simp only [eval,expect_map]
    apply ih
    intro out ho
    exact hfg _ ho
  | oracle prev op args enable ih =>
    simp only [eval,expect_bind,expect_map]
    apply ih
    intro before hb
    apply step_expect_congr_valid ctx op _ _ before.2 hb
    intro after ha
    exact hfg _ ha

end NuSeal.NativeCCA.SamplingModel

namespace NuSeal.NativeCCA.SamplingLazy
open EncodedOracleDAG ClassicalOracleBackend PublicOracleWiring FiniteRealLaw SamplingModel

abbrev Packet {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) := Bits (CachedRowFactory.bundleWidth base ell t)
abbrev Tree {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) (Out : Type*) (budget : Nat) :=
  LazyOracle.Tree (Bits ell) (Packet base ell t) Out budget

def publicTree {p c ell t q b : Nat} {Out : Type*} {base : Primitive (p+1) c}
    (ctx : Context base ell t) (op : Domain) (e : Bool) (args : Bits (arity ell op)) (rows : Rows base ell t q)
    (next : Bits (replyWidth (ell*base.coins) t op) → Rows base ell t (q+1) → Tree base ell t Out b) :
    Tree base ell t Out (b+1) :=
  let seed := Frontend.querySeed op args
  let masked := Frontend.queryMasked op args
  if e then .query seed fun packet =>
    let value := CachedRowFactory.value base ctx.pub seed packet
    next (PublicOracleCircuit.projection base op masked value) (CacheTransition.appendRows rows (true,seed,value))
  else TwoStageLazy.castBudget (by omega) (TwoStageLazy.padLeft 1
    (next (fun _ => false) (CacheTransition.appendRows rows (false,seed,fun _ => false))))

theorem publicTree_law {p c ell t q b : Nat} {Out : Type*} [Fintype Out] {base : Primitive (p+1) c}
    (ctx : Context base ell t) (op : Domain) (e : Bool) (args : Bits (arity ell op)) (rows : Rows base ell t q)
    (hrows : PublicOracleRefinement.ValidRows base ctx.pub rows)
    (next : Bits (replyWidth (ell*base.coins) t op) → Rows base ell t (q+1) → Tree base ell t Out b)
    (test : LazyOracle.Outcome (Bits ell) (Packet base ell t) Out → ℝ) :
    (step ctx (.inl op) e args rows).expect (fun out =>
      (LazyOracle.run (fun _ => uniform (Packet base ell t)) (fun _ _ => false)
        (next out.1 out.2) (SamplingLayout.cache base out.2)).expect test) =
      (LazyOracle.run (fun _ => uniform (Packet base ell t)) (fun _ _ => false)
        (publicTree ctx op e args rows next) (SamplingLayout.cache base rows)).expect test := by
  let seed := Frontend.querySeed op args
  let masked := Frontend.queryMasked op args
  cases e with
  | false =>
    have hs (packet : Packet base ell t) : PublicOracleCircuit.selected base false ctx.pub seed rows packet = fun _ => false :=
      CacheAccess.disabled_reply seed (CachedRowFactory.value base ctx.pub seed packet) rows
    have hp (packet : Packet base ell t) := PublicOracleRefinement.disabled_projection base op ctx.pub seed masked rows packet
    simp only [step,publicTree,Bool.false_eq_true,↓reduceIte,run_cast,run_pad,expect_map]
    change (uniform (Packet base ell t)).expect _ = _
    simp only [show Frontend.querySeed op args = seed from rfl,show Frontend.queryMasked op args = masked from rfl,hp]
    simp only [hs,SamplingLayout.cache_record,Bool.false_eq_true,↓reduceIte,expect_const]
  | true =>
    have hl := SamplingLayout.cache_lookup base ctx.pub rows hrows seed
    cases hc : SamplingLayout.cache base rows seed with
    | none =>
      have hs (packet : Packet base ell t) : PublicOracleCircuit.selected base true ctx.pub seed rows packet =
          CachedRowFactory.value base ctx.pub seed packet := by
        change CacheAccess.reply true seed _ rows = _
        rw [CacheAccess.enabled_reply,hl,hc]
        rfl
      simp only [step,publicTree,↓reduceIte,expect_map,LazyOracle.run]
      simp only [show Frontend.querySeed op args = seed from rfl,show Frontend.queryMasked op args = masked from rfl]
      rw [hc]
      simp only [expect_bind,expect_map,LazyOracle.mark,Bool.false_or]
      apply expect_congr
      intro packet
      simp only [hs,SamplingLayout.cache_record,↓reduceIte,SamplingLayout.packet_value]
    | some packet =>
      have hs (fresh : Packet base ell t) : PublicOracleCircuit.selected base true ctx.pub seed rows fresh =
          CachedRowFactory.value base ctx.pub seed packet := by
        change CacheAccess.reply true seed _ rows = _
        rw [CacheAccess.enabled_reply,hl,hc]
        rfl
      have hu : Function.update (SamplingLayout.cache base rows) seed (some packet) = SamplingLayout.cache base rows := by
        rw [← hc,Function.update_eq_self]
      simp only [step,publicTree,↓reduceIte,expect_map,LazyOracle.run]
      simp only [show Frontend.querySeed op args = seed from rfl,show Frontend.queryMasked op args = masked from rfl]
      rw [hc]
      simp only [hs,SamplingLayout.cache_record,↓reduceIte,SamplingLayout.packet_value,hu,expect_const]

end NuSeal.NativeCCA.SamplingLazy
