import Theoretical.CCA2.Games.NativeCCAReadonlyContext
import Theoretical.CCA2.Implementation.NativeCCACacheToTable
import Theoretical.CCA2.Implementation.NativeCCAPublicOracleResources

set_option backward.isDefEq.respectTransparency false

/-! Shared private state for public queries and table decryption: phase,
complete challenge, unchanged public description, chronological cache slots.
-/
namespace NuSeal.NativeCCA.FiveDomainWiring
open NandArithmetic ClassicalOracleBackend PublicOracleWiring
abbrev Bits := WordEncryption.Bits
abbrev Op := Sum Domain Unit
abbrev coreWidth {p c : Nat} (_base : Primitive (p+1) c) (ell : Nat) := ell*c
abbrev cipherWidth {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) := TableLogic.cipherWidth (coreWidth base ell) t
abbrev contextWidth {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) := 1+cipherWidth base ell t
abbrev stateWidth {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) := contextWidth base ell t+PublicOracleWiring.stateWidth base ell t q
def arity {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) : Op → Nat
  | .inl op => PublicOracleWiring.arity ell op
  | .inr _ => cipherWidth base ell t
def replyWidth {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) : Op → Nat
  | .inl op => PublicOracleWiring.replyWidth (ell*base.coins) t op
  | .inr _ => 2
abbrev inputWidth {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Op) :=
  1+(arity base ell t op+stateWidth base ell t q)

def context {p c ell t : Nat} (_base : Primitive (p+1) c) (phase : Bool) (challenge : TableLogic.Cipher (ell*c) t) :
    Bits (contextWidth _base ell t) := Fin.append (fun _ : Fin 1 => phase) (TableLogic.encodeCipher challenge)

def state {p c ell t q : Nat} (base : Primitive (p+1) c) (phase : Bool) (challenge : TableLogic.Cipher (ell*c) t)
    (pub : Bits p) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) : Bits (stateWidth base ell t q) :=
  Fin.append (context base phase challenge) (Fin.append pub
    (EncodedOracleDAG.Circuit.flattenBundle (fun i => CacheCircuit.encodeRow (rows i))))

def input {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Op) (enabled : Bool)
    (args : Bits (arity base ell t op)) (oldState : Bits (stateWidth base ell t q)) : Bits (inputWidth base ell t q op) :=
  Fin.append (fun _ : Fin 1 => enabled) (Fin.append args oldState)

def enabledIndex {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) : Fin (inputWidth base ell t q (.inr ())) :=
  (0 : Fin 1).castAdd (cipherWidth base ell t+stateWidth base ell t q)
def requestIndex {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat)
    (i : Fin (cipherWidth base ell t)) : Fin (inputWidth base ell t q (.inr ())) :=
  (i.castAdd (stateWidth base ell t q)).natAdd 1
def phaseIndex {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) : Fin (inputWidth base ell t q (.inr ())) :=
  ((((0 : Fin 1).castAdd (cipherWidth base ell t)).castAdd (PublicOracleWiring.stateWidth base ell t q)).natAdd
    (cipherWidth base ell t)).natAdd 1
def challengeIndex {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat)
    (i : Fin (cipherWidth base ell t)) : Fin (inputWidth base ell t q (.inr ())) :=
  (((i.natAdd 1).castAdd (PublicOracleWiring.stateWidth base ell t q)).natAdd (cipherWidth base ell t)).natAdd 1
def rowsIndex {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat)
    (i : Fin (q*rowWidth base ell t)) : Fin (inputWidth base ell t q (.inr ())) :=
  (((i.natAdd p).natAdd (contextWidth base ell t)).natAdd (cipherWidth base ell t)).natAdd 1
def oldStateIndex {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat)
    (i : Fin (stateWidth base ell t q)) : Fin (inputWidth base ell t q (.inr ())) :=
  (i.natAdd (cipherWidth base ell t)).natAdd 1

def tableInput {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) :
    Circuit (inputWidth base ell t q (.inr ())) (TableWiring.dataWidth (ell*c) t q) :=
  (Circuit.select (fun _ : Fin 1 => enabledIndex base ell t q)).fanout
    ((Circuit.select (fun _ : Fin 1 => phaseIndex base ell t q)).fanout
      ((Circuit.select (requestIndex base ell t q)).fanout
        ((Circuit.select (challengeIndex base ell t q)).fanout
          ((CacheToTable.circuit base ell t q).relabel (rowsIndex base ell t q)))))

theorem tableInput_eval {p c ell t q : Nat} (base : Primitive (p+1) c) (enabled phase : Bool)
    (cipher challenge : TableLogic.Cipher (ell*c) t) (pub : Bits p)
    (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) :
    (tableInput base ell t q).eval (input base (.inr ()) enabled (TableLogic.encodeCipher cipher)
      (state base phase challenge pub rows)) =
      TableWiring.input enabled phase cipher challenge
        (fun i => CachedRowFactory.tableRow base (rows i).1 (rows i).2.2) := by
  let x := input base (.inr ()) enabled (TableLogic.encodeCipher cipher) (state base phase challenge pub rows)
  have he : x (enabledIndex base ell t q) = enabled := by simp [x,input,arity,enabledIndex]
  have hp : x (phaseIndex base ell t q) = phase := by simp [x,input,arity,state,context,phaseIndex]
  have hr : x ∘ requestIndex base ell t q = TableLogic.encodeCipher cipher := by funext i; simp [x,input,requestIndex]
  have hc : x ∘ challengeIndex base ell t q = TableLogic.encodeCipher challenge := by
    funext i; simp [x,input,arity,state,context,challengeIndex]
  have hs : x ∘ rowsIndex base ell t q = EncodedOracleDAG.Circuit.flattenBundle
      (fun i => CacheCircuit.encodeRow (rows i)) := by funext i; simp [x,input,arity,state,rowsIndex]
  have hef : x ∘ (fun _ : Fin 1 => enabledIndex base ell t q) = fun _ : Fin 1 => enabled := by funext i; exact he
  have hpf : x ∘ (fun _ : Fin 1 => phaseIndex base ell t q) = fun _ : Fin 1 => phase := by funext i; exact hp
  change (tableInput base ell t q).eval x = _
  simp only [tableInput,Circuit.eval_fanout,Circuit.eval_select,Circuit.eval_relabel,hef,hpf,hr,hc,hs,CacheToTable.circuit_eval]
  rfl

theorem tableInput_gates {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) :
    (tableInput base ell t q).gates = 0 := by simp [tableInput,CacheToTable.circuit_gates]

end NuSeal.NativeCCA.FiveDomainWiring
