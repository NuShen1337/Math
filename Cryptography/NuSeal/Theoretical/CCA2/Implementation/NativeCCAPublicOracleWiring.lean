import Theoretical.CCA2.Implementation.NativeCCACachedRowFactory
import Theoretical.CCA2.Implementation.NativeCCACacheTransition

set_option backward.isDefEq.respectTransparency false

/-! Physical layout of the four public oracle transitions. Runtime state
contains the retained public description and chronological trusted cache.
-/
namespace NuSeal.NativeCCA.PublicOracleWiring
open NandArithmetic
open ClassicalOracleBackend PriorityCircuit

inductive Domain where
  | coins | confirm | pad | auth
  deriving DecidableEq, Fintype

def extra : Domain → Nat
  | .auth => 1
  | _ => 0
abbrev arity (ell : Nat) (op : Domain) := ell+extra op
def replyWidth (g t : Nat) : Domain → Nat
  | .coins => g
  | .confirm | .auth => t
  | .pad => 1

abbrev valueWidth {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) := CachedRowFactory.valueWidth base ell t
abbrev rowWidth {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) := CacheCircuit.rowWidth ell (valueWidth base ell t)
abbrev stateWidth {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) := p+q*rowWidth base ell t
abbrev inputWidth {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain) := 1+(arity ell op+stateWidth base ell t q)
abbrev coins {p c : Nat} (base : Primitive (p+1) c) (ell t : Nat) := CachedRowFactory.bundleWidth base ell t+1
abbrev rawWidth {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain) := inputWidth base ell t q op+coins base ell t
abbrev carrierWidth {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain) :=
  rawWidth base ell t q op+CacheAccess.outputWidth ell (valueWidth base ell t) q

def args {ell : Nat} (op : Domain) (seed : Bits ell) (masked : Bool) : Bits (arity ell op) :=
  Fin.append seed (fun _ : Fin (extra op) => masked)

def input {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) :
    Bits (inputWidth base ell t q op) :=
  Fin.append (fun _ : Fin 1 => e) (Fin.append (args op seed masked) (Fin.append pub
    (EncodedOracleDAG.Circuit.flattenBundle (fun i => CacheCircuit.encodeRow (rows i)))))

def enableIndex {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain) : Fin (inputWidth base ell t q op) :=
  (0 : Fin 1).castAdd (arity ell op+stateWidth base ell t q)
def keyIndex {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain) (i : Fin ell) : Fin (inputWidth base ell t q op) :=
  ((i.castAdd (extra op)).castAdd (stateWidth base ell t q)).natAdd 1
def pubIndex {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain) (i : Fin p) : Fin (inputWidth base ell t q op) :=
  ((i.castAdd (q*rowWidth base ell t)).natAdd (arity ell op)).natAdd 1
def rowsIndex {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain)
    (i : Fin (q*rowWidth base ell t)) : Fin (inputWidth base ell t q op) :=
  ((i.natAdd p).natAdd (arity ell op)).natAdd 1
def authIndex {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) : Fin (inputWidth base ell t q .auth) :=
  (((0 : Fin 1).natAdd ell).castAdd (stateWidth base ell t q)).natAdd 1

def factoryLabels {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain) :
    Fin ((p+ell)+CachedRowFactory.bundleWidth base ell t) → Fin (rawWidth base ell t q op) :=
  Fin.addCases
    (Fin.addCases (fun i => (pubIndex base ell t q op i).castAdd (coins base ell t))
      (fun i => (keyIndex base ell t q op i).castAdd (coins base ell t)))
    (fun i => (i.castAdd 1).natAdd (inputWidth base ell t q op))

def cacheLabels {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain) :
    Fin (CacheAccess.dataWidth ell (valueWidth base ell t) q+1) →
      Fin (rawWidth base ell t q op+valueWidth base ell t) :=
  Fin.addCases
    (Fin.addCases (fun _ : Fin 1 => ((enableIndex base ell t q op).castAdd (coins base ell t)).castAdd (valueWidth base ell t))
      (Fin.addCases (fun i => ((keyIndex base ell t q op i).castAdd (coins base ell t)).castAdd (valueWidth base ell t))
        (Fin.addCases (Fin.natAdd (rawWidth base ell t q op))
          (fun i => ((rowsIndex base ell t q op i).castAdd (coins base ell t)).castAdd (valueWidth base ell t)))))
    (fun i => ((i.natAdd (CachedRowFactory.bundleWidth base ell t)).natAdd
      (inputWidth base ell t q op)).castAdd (valueWidth base ell t))

def valueIndex {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain)
    (i : Fin (valueWidth base ell t)) : Fin (carrierWidth base ell t q op) :=
  (i.castAdd (q*rowWidth base ell t+rowWidth base ell t)).natAdd (rawWidth base ell t q op)

def retainedPubIndex {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain)
    (i : Fin p) : Fin (carrierWidth base ell t q op) :=
  ((pubIndex base ell t q op i).castAdd (coins base ell t)).castAdd (CacheAccess.outputWidth ell (valueWidth base ell t) q)

def retainedRowsIndex {p c : Nat} (base : Primitive (p+1) c) (ell t q : Nat) (op : Domain)
    (i : Fin ((q+1)*rowWidth base ell t)) : Fin (carrierWidth base ell t q op) :=
  ((CacheTransition.chronologicalIndex q (rowWidth base ell t) i).natAdd (valueWidth base ell t)).natAdd
    (rawWidth base ell t q op)

theorem input_enable {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) :
    input base op e pub seed masked rows (enableIndex base ell t q op) = e := by simp [input,enableIndex]

theorem input_key {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) :
    input base op e pub seed masked rows ∘ keyIndex base ell t q op = seed := by
  funext i
  simp [input,keyIndex,args]

theorem input_pub {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) :
    input base op e pub seed masked rows ∘ pubIndex base ell t q op = pub := by funext i; simp [input,pubIndex]

theorem input_rows {p c ell t q : Nat} (base : Primitive (p+1) c) (op : Domain) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) :
    input base op e pub seed masked rows ∘ rowsIndex base ell t q op =
      EncodedOracleDAG.Circuit.flattenBundle (fun i => CacheCircuit.encodeRow (rows i)) := by
  funext i
  simp [input,rowsIndex]

theorem input_auth {p c ell t q : Nat} (base : Primitive (p+1) c) (e : Bool)
    (pub : Bits p) (seed : Bits ell) (masked : Bool) (rows : Fin q → PriorityCircuit.Row ell (valueWidth base ell t)) :
    input base .auth e pub seed masked rows (authIndex base ell t q) = masked := by simp [input,authIndex,args]

end NuSeal.NativeCCA.PublicOracleWiring
