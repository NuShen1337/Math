import Theoretical.CCA2.Games.NativeCCAFrontendCodec
import Theoretical.CCA2.Games.NativeCCAInteractionBudget

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Actual guarded bit-wire syntax translated to the existing Interaction
experiment. Public and decryption sites have separate structural budgets.
Disabled sites append zero bits and produce neither a query nor a seed entry.
The translation is semantic; its tree size is not a native resource bound.
-/
namespace NuSeal.NativeCCA.Frontend
open EncodedOracleDAG ClassicalOracleBackend
open PublicOracleWiring

abbrev Sig {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) :=
  FiveDomainCircuit.signature base ell t
abbrev Tape {p c : Nat} (base : Primitive (p+1) c) (ell : Nat) := Fin ell → Bits base.coins
abbrev Core (ell c : Nat) := Fin ell → Bits c
abbrev IP {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) (R : Type*) (q d : Nat) :=
  Interaction.Program (Bits ell) (Tape base ell) (Core ell c) (Bits t) R q d

def publicCalls {p c ell t n w : Nat} {base : Primitive (p+1) c}
    (program : Program (Sig base ell t) n w) : Nat :=
  match program with
  | .inputs _ => 0
  | .const prev _ | .nand prev _ _ => publicCalls prev
  | .oracle prev (Sum.inl _) _ _ => publicCalls prev+1
  | .oracle prev (Sum.inr _) _ _ => publicCalls prev

def decryptCalls {p c ell t n w : Nat} {base : Primitive (p+1) c}
    (program : Program (Sig base ell t) n w) : Nat :=
  match program with
  | .inputs _ => 0
  | .const prev _ | .nand prev _ _ => decryptCalls prev
  | .oracle prev (Sum.inl _) _ _ => decryptCalls prev
  | .oracle prev (Sum.inr _) _ _ => decryptCalls prev+1

theorem calls_split {p c ell t n w : Nat} {base : Primitive (p+1) c}
    (program : Program (Sig base ell t) n w) :
    program.calls = publicCalls program + decryptCalls program := by
  induction program with
  | inputs => rfl
  | const prev bit ih => exact ih
  | nand prev left right ih => exact ih
  | oracle prev op args enable ih =>
    cases op <;> simp only [Program.calls,publicCalls,decryptCalls] <;> omega

theorem publicCalls_le {p c ell t n w : Nat} {base : Primitive (p+1) c}
    (program : Program (Sig base ell t) n w) : publicCalls program ≤ program.calls := by
  have h := calls_split program
  omega

theorem decryptCalls_le {p c ell t n w : Nat} {base : Primitive (p+1) c}
    (program : Program (Sig base ell t) n w) : decryptCalls program ≤ program.calls := by
  have h := calls_split program
  omega

def querySeed {ell : Nat} (op : Domain) (args : Bits (arity ell op)) : Bits ell :=
  fun i => args (i.castAdd (extra op))

def queryMasked {ell : Nat} : (op : Domain) → Bits (arity ell op) → Bool
  | .auth,args => args ((0 : Fin 1).natAdd ell)
  | _,_ => false

def request {ell : Nat} (op : Domain) (args : Bits (arity ell op)) : Interaction.Request (Bits ell) :=
  PublicOracleRefinement.request op (querySeed op args) (queryMasked op args)

def publicReply {p c ell t : Nat} (base : Primitive (p+1) c) :
    (op : Domain) → Interaction.Reply (Tape base ell) (Bits t) → Bits (replyWidth (ell*base.coins) t op)
  | .coins,.inl tape => Circuit.flattenBundle tape
  | .confirm,.inr (.inl tag) | .auth,.inr (.inl tag) => tag
  | .pad,.inr (.inr bit) => fun _ => bit
  | _,_ => fun _ => false

theorem request_seed {ell : Nat} (op : Domain) (args : Bits (arity ell op)) :
    (request op args).seed = querySeed op args := by cases op <;> rfl

theorem request_args {ell : Nat} (op : Domain) (seed : Bits ell) (masked : Bool) :
    request op (PublicOracleWiring.args op seed masked) =
      PublicOracleRefinement.request op seed masked := by
  have hs : querySeed op (PublicOracleWiring.args op seed masked) = seed := by
    funext i
    exact Fin.append_left seed (fun _ : Fin (extra op) => masked) i
  unfold request
  rw [hs]
  cases op <;> simp [queryMasked,PublicOracleWiring.args,extra,PublicOracleRefinement.request]

def compile {p c ell t n w q d : Nat} {R : Type*} {base : Primitive (p+1) c}
    (program : Program (Sig base ell t) n w) (input : Bits n)
    (next : Bits w → IP base ell t R q d) :
    IP base ell t R (publicCalls program+q) (decryptCalls program+d) :=
  match program with
  | .inputs _ => InteractionBudget.cast (by simp [publicCalls]) (by simp [decryptCalls]) (next input)
  | .const prev bit => compile prev input (fun wires => next (appendBit wires bit))
  | .nand prev left right => compile prev input (fun wires => next (appendBit wires (!(wires left && wires right))))
  | .oracle prev (Sum.inl op) args enable =>
    InteractionBudget.cast (by simp only [publicCalls]; omega) rfl
      (compile prev input (fun wires =>
        if wires enable then
          .publicQuery (request op (wires ∘ args)) (fun reply => next (Fin.append wires (publicReply base op reply)))
        else InteractionBudget.cast (by omega) (by omega)
          (InteractionBudget.pad 1 0 (next (Fin.append wires (fun _ => false))))))
  | .oracle prev (Sum.inr _) args enable =>
    InteractionBudget.cast rfl (by simp only [decryptCalls]; omega)
      (compile prev input (fun wires =>
        if wires enable then
          .decryptQuery (FrontendCodec.decodeCipher (wires ∘ args))
            (fun reply => next (Fin.append wires (TableLogic.encodeReply reply)))
        else InteractionBudget.cast (by omega) (by omega)
          (InteractionBudget.pad 0 1 (next (Fin.append wires (fun _ => false))))))

/-- A direct deterministic evaluation of the actual source wires. The public
oracle is fixed; the table or real decryption callback receives the public
seed history and the complete decoded cipher. No source gate is replaced.
-/
def run {p c ell t n w : Nat} {base : Primitive (p+1) c}
    (o : Oracles (Bits ell) (Tape base ell) (Bits t))
    (decrypt : List (Bits ell) → FrontendCodec.Cipher ell c t → Option Bool)
    (program : Program (Sig base ell t) n w) (input : Bits n) (seeds : List (Bits ell)) :
    Bits w × List (Bits ell) :=
  match program with
  | .inputs _ => (input,seeds)
  | .const prev bit =>
    let pre := run o decrypt prev input seeds
    (appendBit pre.1 bit,pre.2)
  | .nand prev left right =>
    let pre := run o decrypt prev input seeds
    (appendBit pre.1 (!(pre.1 left && pre.1 right)),pre.2)
  | .oracle prev (Sum.inl op) args enable =>
    let pre := run o decrypt prev input seeds
    let raw := pre.1 ∘ args
    if pre.1 enable then
      (Fin.append pre.1 (publicReply base op (Interaction.answer o (request op raw))),
        (request op raw).seed::pre.2)
    else (Fin.append pre.1 (fun _ => false),pre.2)
  | .oracle prev (Sum.inr _) args enable =>
    let pre := run o decrypt prev input seeds
    if pre.1 enable then
      (Fin.append pre.1 (TableLogic.encodeReply (decrypt pre.2 (FrontendCodec.decodeCipher (pre.1 ∘ args)))),pre.2)
    else (Fin.append pre.1 (fun _ => false),pre.2)

end NuSeal.NativeCCA.Frontend
