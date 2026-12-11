import Theoretical.CCA2.Implementation.NativeCCACarryCircuit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! Deterministic physical row execution on every raw native tape. This
supplies the state-frame invariant needed for the actual NAND stage boundary,
without extracting an almost-sure property from a distribution statement.
-/
namespace NuSeal.NativeCCA.SamplingDeterministic
open EncodedOracleDAG ClassicalOracleBackend PublicOracleWiring SamplingModel

def step {p c ell t q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (op : FiveDomainWiring.Op) (e : Bool) (args : Bits (FiveDomainWiring.arity base ell t op))
    (rows : Rows base ell t q) (tape : Bits (FiveDomainCircuit.primitive base ell t q op).coins) :
    Bits (FiveDomainWiring.replyWidth base ell t op) × Rows base ell t (q+1) :=
  match op with
  | .inl op =>
    let seed := Frontend.querySeed op args
    let selected := PublicOracleCircuit.selected base e ctx.pub seed rows (fun i => tape (i.castAdd 1))
    (PublicOracleCircuit.projection base op (Frontend.queryMasked op args) selected,
      CacheTransition.appendRows rows (e,seed,selected))
  | .inr _ =>
    (TableLogic.encodeReply (TableLogic.decrypt e ctx.phase ctx.challenge (TableLogic.decodeCipher args)
      (List.ofFn (fun i => CachedRowFactory.tableRow base (rows i).1 (rows i).2.2)).reverse),
      CacheTransition.appendRows rows (FiveDomainCircuit.blankRow base ell t))

theorem step_run {p c ell t q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (op : FiveDomainWiring.Op) (e : Bool) (args : Bits (FiveDomainWiring.arity base ell t op))
    (rows : Rows base ell t q) (tape : Bits (FiveDomainCircuit.primitive base ell t q op).coins) :
    (FiveDomainCircuit.primitive base ell t q op).run (FiveDomainWiring.input base op e args (state ctx rows)) tape =
      Fin.append (step ctx op e args rows tape).1 (state ctx (step ctx op e args rows tape).2) := by
  cases op with
  | inl op =>
    have ht : Fin.append (fun i : Fin (CachedRowFactory.bundleWidth base ell t) => tape (i.castAdd 1))
        (fun i : Fin 1 => tape (i.natAdd (CachedRowFactory.bundleWidth base ell t))) = tape := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    have h := FiveDomainCircuit.public_run base op e ctx.phase ctx.challenge ctx.pub
      (Frontend.querySeed op args) (Frontend.queryMasked op args) rows
      (fun i => tape (i.castAdd 1)) (fun i => tape (i.natAdd (CachedRowFactory.bundleWidth base ell t)))
    simpa only [SamplingLayout.args_roundtrip,ht,state,step] using h
  | inr unused =>
    cases unused
    have h := FiveDomainCircuit.decrypt_run base e ctx.phase (TableLogic.decodeCipher args) ctx.challenge ctx.pub rows tape
    simpa only [TableLogic.encode_decode,state,step] using h

def run {p c ell t n w q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (program : Program (Frontend.Sig base ell t) n w) (input : Bits n) (rows : Rows base ell t q)
    (tape : Bits (StatefulBackend.coins (SamplingLayout.implementation base ell t q) program)) :
    Bits w × Rows base ell t (q+program.calls) :=
  match program with
  | .inputs _ => (input,rows)
  | .const prev bit =>
    let pre := run ctx prev input rows tape
    (appendBit pre.1 bit,pre.2)
  | .nand prev left right =>
    let pre := run ctx prev input rows tape
    (appendBit pre.1 (!(pre.1 left && pre.1 right)),pre.2)
  | .oracle prev op args enable =>
    let pre := run ctx prev input rows (fun i => tape (i.castAdd (FiveDomainCircuit.primitive base ell t (q+prev.calls) op).coins))
    let post := step ctx op (pre.1 enable) (pre.1 ∘ args) pre.2
      (fun i => tape (i.natAdd (StatefulBackend.coins (SamplingLayout.implementation base ell t q) prev)))
    (Fin.append pre.1 post.1,post.2)

theorem run_native {p c ell t n w q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (program : Program (Frontend.Sig base ell t) n w) (input : Bits n) (rows : Rows base ell t q)
    (tape : Bits (StatefulBackend.coins (SamplingLayout.implementation base ell t q) program)) :
    StatefulBackend.run (SamplingLayout.implementation base ell t q) program input (state ctx rows) tape =
      ((run ctx program input rows tape).1,state ctx (run ctx program input rows tape).2) := by
  induction program with
  | inputs => rfl
  | const prev bit ih => simp only [StatefulBackend.run,run,ih]
  | nand prev left right ih => simp only [StatefulBackend.run,run,ih]
  | oracle prev op args enable ih =>
    simp only [StatefulBackend.run,run,ih]
    change (Fin.append _ (StatefulBackend.first
      ((FiveDomainCircuit.primitive base ell t (q+prev.calls) op).run (FiveDomainWiring.input base op _ _ _) _)),
      StatefulBackend.second ((FiveDomainCircuit.primitive base ell t (q+prev.calls) op).run (FiveDomainWiring.input base op _ _ _) _)) = _
    rw [step_run,SamplingLayout.first_append,SamplingLayout.second_append]
    rfl

theorem carry_run {p c ell t n m q : Nat} {base : Primitive (p+1) c} (ctx : Context base ell t)
    (source : Circuit (Frontend.Sig base ell t) n m) (input : Bits n) (rows : Rows base ell t q)
    (seed : Bits 1) (tape : Bits (StatefulBackend.coins (SamplingLayout.implementation base ell t q) source.program)) :
    (CarryCircuit.primitive (SamplingLayout.implementation base ell t q) source).run
      (Fin.append input (state ctx rows)) (Fin.append seed tape) =
      Fin.append ((run ctx source.program input rows tape).1 ∘ source.output)
        (state ctx (run ctx source.program input rows tape).2) := by
  rw [CarryCircuit.primitive_run,run_native]

end NuSeal.NativeCCA.SamplingDeterministic
