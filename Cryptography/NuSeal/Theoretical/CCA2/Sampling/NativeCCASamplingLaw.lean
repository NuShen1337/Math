import Theoretical.CCA2.Sampling.NativeCCASamplingInteraction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! Complete native fair-tape execution versus the existing uniform word
random-oracle Interaction experiment, for every finite observation of actual
source wires and ordered public history. The decoder is a total projection
of the actual retained state. Efficiency of a chosen observation is separate.
-/
namespace NuSeal.NativeCCA.SamplingLaw
open EncodedOracleDAG ClassicalOracleBackend PublicOracleWiring FiniteRealLaw
open SamplingModel SamplingLazy SamplingAgreement

def wordDecode {p c ell t : Nat} (base : Primitive (p+1) c) (packet : Packet base ell t) :
    InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t) :=
  let b := OracleBundle.decode packet
  ((WordEncryption.flatEquiv ell base.coins).symm b.1,b.2)

def wordEncode {p c ell t : Nat} (_base : Primitive (p+1) c)
    (word : InteractionLazy.Bundle (Frontend.Tape _base ell) (Bits t)) : Packet _base ell t :=
  OracleBundle.encode (FrontendCache.flatBundle word)

theorem decode_encode {p c ell t : Nat} (base : Primitive (p+1) c)
    (word : InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) : wordDecode base (wordEncode base word) = word := by
  rw [wordDecode,wordEncode,OracleBundle.decode_encode]
  have hf : (WordEncryption.flatEquiv ell base.coins).symm (EncodedOracleDAG.Circuit.flattenBundle word.1) = word.1 :=
    (WordEncryption.flatEquiv ell base.coins).symm_apply_apply word.1
  simp only [FrontendCache.flatBundle,hf]

theorem encode_decode {p c ell t : Nat} (base : Primitive (p+1) c) (packet : Packet base ell t) :
    wordEncode base (wordDecode base packet) = packet := by
  have hf : EncodedOracleDAG.Circuit.flattenBundle ((WordEncryption.flatEquiv ell base.coins).symm (OracleBundle.decode packet).1) =
      (OracleBundle.decode packet).1 := (WordEncryption.flatEquiv ell base.coins).apply_symm_apply (OracleBundle.decode packet).1
  simp only [wordEncode,wordDecode,FrontendCache.flatBundle,hf]
  have h := OracleBundle.encode_decode packet
  cases hx : OracleBundle.decode packet with
  | mk a b => simpa only [hx] using h

def functionEquiv {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) :
    (Bits ell → Packet base ell t) ≃ (Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) where
  toFun full := fun seed => wordDecode base (full seed)
  invFun full := FrontendCache.packet base full
  left_inv full := by funext seed; exact encode_decode base (full seed)
  right_inv full := by funext seed; exact decode_encode base (full seed)

theorem uniform_word_functions {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) :
    (uniform (Bits ell → Packet base ell t)).map (functionEquiv base ell t) =
      uniform (Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) :=
  uniform_map_equivalence (functionEquiv base ell t)

def readRows {p c ell t q : Nat} (base : Primitive (p+1) c)
    (raw : Bits (FiveDomainWiring.stateWidth base ell t q)) : Rows base ell t q :=
  fun i =>
    let row : Bits (rowWidth base ell t) := fun j => raw (((finProdFinEquiv (i,j)).natAdd p).natAdd (FiveDomainWiring.contextWidth base ell t))
    (row (((0 : Fin 1).castAdd ell).castAdd (valueWidth base ell t)),
      (fun j => row ((j.natAdd 1).castAdd (valueWidth base ell t))),fun j => row (j.natAdd (1+ell)))

theorem read_state {p c ell t q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t) (rows : Rows base ell t q) :
    readRows base (state ctx rows) = rows := by
  funext i
  apply Prod.ext
  · simp [readRows,state,FiveDomainWiring.state,CacheCircuit.encodeRow]
  · apply Prod.ext <;> funext j <;> simp [readRows,state,FiveDomainWiring.state,CacheCircuit.encodeRow]

def emptyRows {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) : Rows base ell t 0 := Fin.elim0

theorem empty_cache {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) :
    SamplingLayout.cache base (emptyRows base ell t) = LazyOracle.empty := by
  funext seed
  simp [SamplingLayout.cache,emptyRows,CacheHistory.visible,SparseCache.lookup,LazyOracle.empty]

theorem completion_empty {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) :
    ResidualOracle.completion (uniform (Packet base ell t)) (LazyOracle.empty : LazyOracle.Cache (Bits ell) (Packet base ell t)) =
      uniform (Bits ell → Packet base ell t) := by
  apply eq_of_expect_eq
  intro test
  have hf : ResidualOracle.fill (LazyOracle.empty : LazyOracle.Cache (Bits ell) (Packet base ell t)) = id := by
    funext raw seed
    rfl
  simp only [ResidualOracle.completion,expect_map,hf]
  rw [← uniform_pi]
  rfl

theorem complete_native_Interaction_observation_law {p c ell t n w : Nat} {Out : Type*} [Fintype Out]
    {base : Primitive (p+1) c} (ctx : Context base ell t)
    (program : Program (Frontend.Sig base ell t) n w) (input : Bits n) (finish : Bits w → List (Bits ell) → Out) :
    (uniform (Bits (StatefulBackend.coins (SamplingLayout.implementation base ell t 0) program))).map
      (fun tape =>
        let out := StatefulBackend.run (SamplingLayout.implementation base ell t 0) program input (state ctx (emptyRows base ell t)) tape
        finish out.1 (seeds (readRows base out.2))) =
      (uniform (Bits ell → InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t))).map (fun full =>
        finish (sourceRun ctx full program input (emptyRows base ell t)).1
          (sourceRun ctx full program input (emptyRows base ell t)).2) := by
  let rows := emptyRows base ell t
  have hv : PublicOracleRefinement.ValidRows base ctx.pub rows := by intro i; exact Fin.elim0 i
  let next : Bits w → Rows base ell t (0+program.calls) → Tree base ell t Out 0 :=
    fun wires after => .done (finish wires (seeds after))
  let tree := SamplingLazy.compile ctx program input rows next
  have ht := complete_native_tape_law ctx program input rows
  have hc := compile_expect ctx program input rows hv next
  have he := ResidualOracle.eager_lazy_output (uniform (Packet base ell t)) (fun _ _ => false) tree (SamplingLayout.cache base rows)
  apply eq_of_expect_eq
  intro test
  have ht' := congrArg (fun law => law.expect (fun out => test (finish out.1 (seeds (readRows base out.2))))) ht
  simp only [expect_map,read_state] at ht'
  rw [expect_map,expect_map]
  calc
    _ = (eval ctx program input rows).expect (fun out => test (finish out.1 (seeds out.2))) := ht'
    _ = (LazyOracle.run (fun _ => uniform (Packet base ell t)) (fun _ _ => false) tree (SamplingLayout.cache base rows)).expect
        (fun out => test out.1) := by
      simpa only [next,LazyOracle.run,expect_pure,tree] using hc (fun out => test out.1)
    _ = (uniform (Bits ell → Packet base ell t)).expect (fun full =>
        test (ResidualOracle.runFunction (fun _ _ => false) tree (SamplingLayout.cache base rows) full).1) := by
      have he' := congrArg (fun law => law.expect (fun out => test out.1)) he
      simpa only [rows,empty_cache,completion_empty,expect_map] using he'.symm
    _ = (uniform (Bits ell → Packet base ell t)).expect (fun raw => test (finish
        (sourceRun ctx ((functionEquiv base ell t) raw) program input rows).1
        (sourceRun ctx ((functionEquiv base ell t) raw) program input rows).2)) := by
      apply expect_congr
      intro raw
      have ha : FrontendCache.RowsAgree base ctx.pub ((functionEquiv base ell t) raw) rows := by intro i; exact Fin.elim0 i
      have hp := compile_result ctx ((functionEquiv base ell t) raw) program input rows ha next finish
        (fun wires after _ => rfl)
      rw [show FrontendCache.packet base ((functionEquiv base ell t) raw) = raw from (functionEquiv base ell t).left_inv raw] at hp
      rw [show (ResidualOracle.runFunction (fun _ _ => false) tree (SamplingLayout.cache base rows) raw).1 = _ from hp]
    _ = _ := by
      have hw := congrArg (fun law => law.expect (fun full => test (finish
        (sourceRun ctx full program input rows).1 (sourceRun ctx full program input rows).2))) (uniform_word_functions base ell t)
      simpa only [expect_map] using hw

end NuSeal.NativeCCA.SamplingLaw
