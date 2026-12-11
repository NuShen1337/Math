import Theoretical.Recovery.FinalRecoveryCircuit
import Theoretical.Transfer.VerifiedSearch

/-! # Real mux selection of the first checked candidate

Selection is an explicit NAND fold. It reads only already-computed packet
flags; in the combined recovery graph those flags come from the original final
source checker. Candidate bits and presence are emitted as ordinary bits.
-/
set_option maxHeartbeats 400000
noncomputable section
namespace NuSeal.FinalRecoveryCircuit
open Compiler NandArithmetic
open scoped BigOperators

abbrev Packet (a : Nat) := Fin (a + 1) → Bool

def present {a : Nat} (p : Packet a) : Bool := p (Fin.last a)
def candidate {a : Nat} (p : Packet a) : Fin a → Bool := fun i => p i.castSucc

def packet {a : Nat} (x : Fin a → Bool) (flag : Bool) : Packet a :=
  Fin.append x (fun _ : Fin 1 => flag)

@[simp] theorem present_packet {a : Nat} (x : Fin a → Bool) (flag : Bool) :
    present (packet x flag) = flag := by
  change Fin.append x (fun _ : Fin 1 => flag) ((0 : Fin 1).natAdd a) = flag
  rw [Fin.append_right]

@[simp] theorem candidate_packet {a : Nat} (x : Fin a → Bool) (flag : Bool) :
    candidate (packet x flag) = x := by
  funext i
  change Fin.append x (fun _ : Fin 1 => flag) (i.castAdd 1) = x i
  rw [Fin.append_left]

def optionPacket {a : Nat} : Option (Fin a → Bool) → Packet a
  | none => fun _ => false
  | some x => packet x true

def packetDecode {a : Nat} (p : Packet a) : Option (Fin a → Bool) :=
  if present p then some (candidate p) else none

@[simp] theorem packetDecode_optionPacket {a : Nat} (x : Option (Fin a → Bool)) :
    packetDecode (optionPacket x) = x := by
  cases x with
  | none => rfl
  | some x => simp [optionPacket, packetDecode]

/-- Each candidate bit, including presence, uses an actual eight-NAND mux. -/
def choosePacket (a : Nat) : Circuit ((a + 1) + (a + 1)) (a + 1) :=
  Circuit.bundle fun i => Circuit.mux.relabel fun j =>
    if j = 0 then (Fin.last a).castAdd (a + 1)
    else if j = 1 then i.castAdd (a + 1) else i.natAdd (a + 1)

@[simp] theorem choosePacket_eval (a : Nat) (x y : Packet a) :
    (choosePacket a).eval (Fin.append x y) = if present x then x else y := by
  funext i
  simp only [choosePacket, Circuit.eval_bundle, Circuit.eval_relabel, Circuit.eval_mux]
  change (if Fin.append x y ((Fin.last a).castAdd (a + 1)) then
    Fin.append x y (i.castAdd (a + 1)) else Fin.append x y (i.natAdd (a + 1))) = _
  rw [Fin.append_left, Fin.append_left, Fin.append_right]
  cases h : present x <;> simp [present] at h ⊢ <;> simp [h]

@[simp] theorem choosePacket_gates (a : Nat) : (choosePacket a).gates = 8 * (a + 1) := by
  simp [choosePacket, Nat.mul_comm]

def firstPackets {a : Nat} : List (Packet a) → Packet a
  | [] => fun _ => false
  | x :: xs => if present x then x else firstPackets xs

/-- Empty folds synthesize false from an arbitrary ordinary-input seed. -/
def firstPacketCircuit {n a : Nat} (seed : Fin n) :
    {R : Nat} → (Fin R → Circuit n (a + 1)) → Circuit n (a + 1)
  | 0, _ => (KESelectorCircuit.constants seed).mapOutput (fun _ => 0)
  | _R + 1, cs => ((cs 0).fanout (firstPacketCircuit seed (fun i => cs i.succ))).comp (choosePacket a)

theorem firstPacketCircuit_eval {n a R : Nat} (seed : Fin n)
    (cs : Fin R → Circuit n (a + 1)) (x : Fin n → Bool) :
    (firstPacketCircuit seed cs).eval x = firstPackets (List.ofFn (fun i => (cs i).eval x)) := by
  induction R with
  | zero => simp [firstPacketCircuit, firstPackets, Function.comp_def]
  | succ R ih =>
    rw [firstPacketCircuit, Circuit.eval_comp, Circuit.eval_fanout, choosePacket_eval, ih,
      List.ofFn_succ, firstPackets]

theorem firstPacketCircuit_gates {n a R : Nat} (seed : Fin n)
    (cs : Fin R → Circuit n (a + 1)) :
    (firstPacketCircuit seed cs).gates = (∑ i, (cs i).gates) + R * (8 * (a + 1)) + 3 := by
  induction R with
  | zero => simp [firstPacketCircuit]
  | succ R ih =>
    simp only [firstPacketCircuit, Circuit.gates_comp, Circuit.gates_fanout, choosePacket_gates, ih,
      Fin.sum_univ_succ]
    ring

/-- Proof-side specification only: the physical selector has no verifier callback. -/
theorem firstPackets_checked {a : Nat} (check : (Fin a → Bool) → Bool)
    (xs : List (Fin a → Bool)) :
    firstPackets (xs.map (fun x => packet x (check x))) =
      optionPacket (VerifiedSearch.first check xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, firstPackets, present_packet, VerifiedSearch.first]
    cases h : check x <;> simp [ih, optionPacket]

/-- The mux output denotes exactly the first genuinely checked raw candidate. -/
theorem packetDecode_firstPackets_checked {a : Nat} (check : (Fin a → Bool) → Bool)
    (xs : List (Fin a → Bool)) :
    packetDecode (firstPackets (xs.map (fun x => packet x (check x)))) =
      VerifiedSearch.first check xs := by
  rw [firstPackets_checked, packetDecode_optionPacket]

end NuSeal.FinalRecoveryCircuit
