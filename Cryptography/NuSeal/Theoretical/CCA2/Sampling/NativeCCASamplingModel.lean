import Theoretical.CCA2.Sampling.NativeCCASamplingLayout

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! A typed physical cache execution, derived from the actual five-operation
native implementation. Every public site reserves a complete fresh packet,
including hits and disabled sites; the transition's law integrates unused
packet and synthesis bits. Decryption retains the same full private state.
-/
namespace NuSeal.NativeCCA.SamplingModel
open EncodedOracleDAG ClassicalOracleBackend PublicOracleWiring FiniteRealLaw

abbrev Rows {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) :=
  Fin q → PriorityCircuit.Row ell (valueWidth base ell t)

structure Context {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) where
  pub : Bits p
  phase : Bool
  challenge : TableLogic.Cipher (ell*c) t

def state {p c ell t q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (rows : Rows base ell t q) : Bits (FiveDomainWiring.stateWidth base ell t q) :=
  FiveDomainWiring.state base ctx.phase ctx.challenge ctx.pub rows

noncomputable def step {p c ell t q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (op : FiveDomainWiring.Op) (e : Bool) (args : Bits (FiveDomainWiring.arity base ell t op))
    (rows : Rows base ell t q) : FiniteRealLaw (Bits (FiveDomainWiring.replyWidth base ell t op) × Rows base ell t (q+1)) :=
  match op with
  | .inl op =>
    let seed := Frontend.querySeed op args
    let masked := Frontend.queryMasked op args
    (uniform (Bits (CachedRowFactory.bundleWidth base ell t))).map fun packet =>
      let selected := PublicOracleCircuit.selected base e ctx.pub seed rows packet
      (PublicOracleCircuit.projection base op masked selected,CacheTransition.appendRows rows (e,seed,selected))
  | .inr _ =>
    pure (TableLogic.encodeReply (TableLogic.decrypt e ctx.phase ctx.challenge (TableLogic.decodeCipher args)
      (List.ofFn (fun i => CachedRowFactory.tableRow base (rows i).1 (rows i).2.2)).reverse),
      CacheTransition.appendRows rows (FiveDomainCircuit.blankRow base ell t))

theorem step_law {p c ell t q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (op : FiveDomainWiring.Op) (e : Bool) (args : Bits (FiveDomainWiring.arity base ell t op))
    (rows : Rows base ell t q) :
    (FiveDomainCircuit.primitive base ell t q op).law (FiveDomainWiring.input base op e args (state ctx rows)) =
      (step ctx op e args rows).map (fun out => Fin.append out.1 (state ctx out.2)) := by
  cases op with
  | inl op =>
    apply eq_of_expect_eq
    intro test
    have hh := congrArg (fun law => law.expect test)
      (FiveDomainCircuit.public_law base op e ctx.phase ctx.challenge ctx.pub
        (Frontend.querySeed op args) (Frontend.queryMasked op args) rows)
    simpa only [SamplingLayout.args_roundtrip,step,expect_map,state] using hh
  | inr unused =>
    cases unused
    apply eq_of_expect_eq
    intro test
    have hh := congrArg (fun law => law.expect test)
      (FiveDomainCircuit.decrypt_law base e ctx.phase (TableLogic.decodeCipher args) ctx.challenge ctx.pub rows)
    simpa only [TableLogic.encode_decode,step,expect_map,expect_pure,state] using hh

noncomputable def eval {p c ell t n w q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (program : Program (Frontend.Sig base ell t) n w) (input : Bits n) (rows : Rows base ell t q) :
    FiniteRealLaw (Bits w × Rows base ell t (q+program.calls)) :=
  match program with
  | .inputs _ => pure (input,rows)
  | .const prev bit => (eval ctx prev input rows).map (fun out => (appendBit out.1 bit,out.2))
  | .nand prev left right => (eval ctx prev input rows).map (fun out => (appendBit out.1 (!(out.1 left && out.1 right)),out.2))
  | .oracle prev op args enable => (eval ctx prev input rows).bind fun out =>
    (step ctx op (out.1 enable) (out.1 ∘ args) out.2).map (fun after => (Fin.append out.1 after.1,after.2))

theorem eval_native {p c ell t n w q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (program : Program (Frontend.Sig base ell t) n w) (input : Bits n) (rows : Rows base ell t q) :
    StatefulBackend.eval (SamplingLayout.implementation base ell t q) program input (state ctx rows) =
      (eval ctx program input rows).map (fun out => (out.1,state ctx out.2)) := by
  induction program with
  | inputs =>
    apply eq_of_expect_eq
    intro test
    simp only [StatefulBackend.eval,eval,expect_pure,expect_map]
  | const prev bit ih =>
    apply eq_of_expect_eq
    intro test
    simp only [StatefulBackend.eval,eval,ih,expect_map]
  | nand prev left right ih =>
    apply eq_of_expect_eq
    intro test
    simp only [StatefulBackend.eval,eval,ih,expect_map]
  | oracle prev op args enable ih =>
    apply eq_of_expect_eq
    intro test
    simp only [StatefulBackend.eval,eval,ih,expect_bind,expect_map]
    apply expect_congr
    intro before
    change ((FiveDomainCircuit.primitive base ell t (q+prev.calls) op).law
      (FiveDomainWiring.input base op (before.1 enable) (before.1 ∘ args) (state ctx before.2))).expect _ = _
    rw [step_law]
    simp only [expect_map,SamplingLayout.first_append,SamplingLayout.second_append]

/-- The original full fair tape, including every reserved but ignored block,
has exactly the typed physical execution law. No event is conditioned away.
-/
theorem complete_native_tape_law {p c ell t n w q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (program : Program (Frontend.Sig base ell t) n w) (input : Bits n) (rows : Rows base ell t q) :
    (uniform (Bits (StatefulBackend.coins (SamplingLayout.implementation base ell t q) program))).map
      (StatefulBackend.run (SamplingLayout.implementation base ell t q) program input (state ctx rows)) =
      (eval ctx program input rows).map (fun out => (out.1,state ctx out.2)) := by
  rw [StatefulBackend.run_law,eval_native]

end NuSeal.NativeCCA.SamplingModel
