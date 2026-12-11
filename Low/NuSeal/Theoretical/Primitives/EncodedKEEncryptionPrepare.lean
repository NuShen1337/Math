import Theoretical.Primitives.GCProgramSerializationResources

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Reconstructed physical preparation for KE. All secrets are input bits;
receiver images are evaluated by the supplied first-message NAND circuit. -/
namespace NuSeal.EncodedKEEncryption
open NandArithmetic GarblingCircuit
open scoped BigOperators

abbrev freshLength (a r : Nat) := a+a*(2*r)
def inputLength (Lw known r keyWidth : Nat) := 1+(Lw*keyWidth+(known+freshLength (Lw+known) r))
def seed (Lw known r keyWidth : Nat) : Fin (inputLength Lw known r keyWidth) :=
  ⟨0, by unfold inputLength; omega⟩
def keySlot {Lw keyWidth : Nat} (known r : Nat) (i : Fin Lw) (j : Fin keyWidth) :
    Fin (inputLength Lw known r keyWidth) :=
  ((finProdFinEquiv (i,j)).castAdd (known+freshLength (Lw+known) r)).natAdd 1
def knownSlot {known : Nat} (Lw r keyWidth : Nat) (i : Fin known) :
    Fin (inputLength Lw known r keyWidth) :=
  ((i.castAdd (freshLength (Lw+known) r)).natAdd (Lw*keyWidth)).natAdd 1
def freshSlot {Lw known r keyWidth : Nat} (i : Fin (freshLength (Lw+known) r)) :
    Fin (inputLength Lw known r keyWidth) := ((i.natAdd known).natAdd (Lw*keyWidth)).natAdd 1
def maskSlot {Lw known : Nat} (r keyWidth : Nat) (i : Fin (Lw+known)) :
    Fin (inputLength Lw known r keyWidth) := freshSlot (i.castAdd ((Lw+known)*(2*r)))
def tapeSlot {Lw known r : Nat} (keyWidth : Nat) (i : Fin (Lw+known)) (b : Bool) (j : Fin r) :
    Fin (inputLength Lw known r keyWidth) :=
  freshSlot ((finProdFinEquiv (i,finProdFinEquiv ((if b then (1 : Fin 2) else 0),j))).natAdd (Lw+known))
def readKeys {Lw known r keyWidth : Nat} (x : Bits (inputLength Lw known r keyWidth)) :
    Fin Lw → Bits keyWidth := fun i j => x (keySlot known r i j)
def readKnown {Lw known r keyWidth : Nat} (x : Bits (inputLength Lw known r keyWidth)) :
    Bits known := fun i => x (knownSlot Lw r keyWidth i)
def readMask {Lw known r keyWidth : Nat} (x : Bits (inputLength Lw known r keyWidth)) :
    Bits (Lw+known) := fun i => x (maskSlot r keyWidth i)
def readTapes {Lw known r keyWidth : Nat} (x : Bits (inputLength Lw known r keyWidth)) :
    Garbling.Tapes (Lw+known) (Bits r) := fun i b j => x (tapeSlot keyWidth i b j)
def encodeInput {Lw known r keyWidth : Nat} (enable : Bool) (keys : Fin Lw → Bits keyWidth)
    (knownInput : Bits known) (fresh : Bits (freshLength (Lw+known) r)) :
    Bits (inputLength Lw known r keyWidth) :=
  Fin.append (fun _ : Fin 1 => enable)
    (Fin.append (fun p => keys (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      (Fin.append knownInput fresh))
@[simp] theorem readKeys_encodeInput {Lw known r keyWidth : Nat} (enable : Bool)
    (keys : Fin Lw → Bits keyWidth) (knownInput : Bits known) (fresh : Bits (freshLength (Lw+known) r)) :
    readKeys (encodeInput enable keys knownInput fresh) = keys := by
  funext i j
  simp only [readKeys, encodeInput, keySlot, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply]
@[simp] theorem readKnown_encodeInput {Lw known r keyWidth : Nat} (enable : Bool)
    (keys : Fin Lw → Bits keyWidth) (knownInput : Bits known) (fresh : Bits (freshLength (Lw+known) r)) :
    readKnown (encodeInput enable keys knownInput fresh) = knownInput := by
  funext i
  simp [readKnown, encodeInput, knownSlot]

def constant {Lw known r keyWidth width : Nat} (b : Bool) :
    Circuit (inputLength Lw known r keyWidth) width :=
  (KESelectorCircuit.constants (seed Lw known r keyWidth)).mapOutput
    (fun _ => if b then (1 : Fin 2) else 0)
@[simp] theorem constant_eval {Lw known r keyWidth width : Nat} (b : Bool)
    (x : Bits (inputLength Lw known r keyWidth)) :
    (constant (width := width) b).eval x = fun _ => b := by
  funext i
  cases b <;> simp [constant]
@[simp] theorem constant_gates {Lw known r keyWidth width : Nat} (b : Bool) :
    (constant (Lw := Lw) (known := known) (r := r) (keyWidth := keyWidth) (width := width) b).gates = 3 := by
  simp [constant]
def imageCircuit {Lw known r k fg keyWidth : Nat} (f : Bounded (1+r) k fg)
    (i : Fin (Lw+known)) (b : Bool) : Circuit (inputLength Lw known r keyWidth) k :=
  ((constant (width := 1) false).fanout (Circuit.select (tapeSlot keyWidth i b))).comp f.val
@[simp] theorem imageCircuit_eval {Lw known r k fg keyWidth : Nat} (f : Bounded (1+r) k fg)
    (i : Fin (Lw+known)) (b : Bool) (x : Bits (inputLength Lw known r keyWidth)) :
    (imageCircuit f i b).eval x = first f false (readTapes x i b) := by
  simp only [imageCircuit, Circuit.eval_comp, Circuit.eval_fanout, constant_eval, Circuit.eval_select]
  rfl
@[simp] theorem imageCircuit_gates {Lw known r k fg keyWidth : Nat} (f : Bounded (1+r) k fg)
    (i : Fin (Lw+known)) (b : Bool) :
    (imageCircuit (keyWidth := keyWidth) f i b).gates = 3+f.val.gates := by simp [imageCircuit]
def imagesCircuit {Lw known r k fg keyWidth : Nat} (f : Bounded (1+r) k fg) :
    Circuit (inputLength Lw known r keyWidth) ((Lw+known)*(2*k)) :=
  Circuit.bundle fun p =>
    (imageCircuit f (finProdFinEquiv.symm p).1
      ((finProdFinEquiv.symm (finProdFinEquiv.symm p).2).1.val == 1)).mapOutput
      (fun _ => (finProdFinEquiv.symm (finProdFinEquiv.symm p).2).2)
def dataCircuit {Lw known r k fg keyWidth : Nat} (f : Bounded (1+r) k fg) :
    Circuit (inputLength Lw known r keyWidth) (GCProgramSerialization.dataLength (Lw+known) r k) :=
  (constant (width := 1) true).fanout ((Circuit.select (maskSlot r keyWidth)).fanout
    ((imagesCircuit f).fanout ((constant (width := Lw+known) false).fanout
      ((constant (width := (Lw+known)*r) false).fanout
        ((constant (width := 2) false).fanout (constant (width := Lw+known) false))))))
theorem dataCircuit_eval {Lw known r k fg keyWidth : Nat} (f : Bounded (1+r) k fg)
    (x : Bits (inputLength Lw known r keyWidth)) :
    (dataCircuit f).eval x = GCProgramSerialization.dataBits true (readMask x)
      (Garbling.honestImages (first f) (readTapes x)) (fun _ => false)
      (fun _ _ => false) none (fun _ => false) := by
  have hi : (imagesCircuit (Lw := Lw) (known := known) (keyWidth := keyWidth) f).eval x =
      fun p => Garbling.honestImages (first f) (readTapes x) (finProdFinEquiv.symm p).1
        ((finProdFinEquiv.symm (finProdFinEquiv.symm p).2).1.val == 1)
        (finProdFinEquiv.symm (finProdFinEquiv.symm p).2).2 := by
    funext p
    simp [imagesCircuit, Garbling.honestImages]
  simp only [dataCircuit, Circuit.eval_fanout, constant_eval, Circuit.eval_select, hi]
  rfl

def descriptorCircuit {Lw known r k fg cg keyWidth : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit (Lw+known) cg) :
    Circuit (inputLength Lw known r keyWidth) (descriptionLength (Lw+known) r k 2 fg cg) :=
  (dataCircuit f).comp (GCProgramSerialization.generator
    (GCProgramSerialization.ordinaryControls (Lw+known) r k)
    (GCProgramSerialization.dataSeed (Lw+known) r k) f c)
theorem descriptorCircuit_exact {Lw known r k fg cg keyWidth : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit (Lw+known) cg) (x : Bits (inputLength Lw known r keyWidth)) :
    (descriptorCircuit f c).eval x = description (optionCode f
      (.image c (readMask x) (Garbling.honestImages (first f) (readTapes x)))) := by
  rw [descriptorCircuit, Circuit.eval_comp, dataCircuit_eval, GCProgramSerialization.ordinaryGenerator_exact]
  rfl
@[simp] theorem imagesCircuit_gates {Lw known r k fg keyWidth : Nat} (f : Bounded (1+r) k fg) :
    (imagesCircuit (Lw := Lw) (known := known) (keyWidth := keyWidth) f).gates =
      ((Lw+known)*(2*k))*(3+f.val.gates) := by
  simp [imagesCircuit, Finset.sum_const, Nat.mul_comm]
@[simp] theorem dataCircuit_gates {Lw known r k fg keyWidth : Nat} (f : Bounded (1+r) k fg) :
    (dataCircuit (Lw := Lw) (known := known) (keyWidth := keyWidth) f).gates =
      15+((Lw+known)*(2*k))*(3+f.val.gates) := by simp [dataCircuit]; omega
theorem descriptorCircuit_gates_le {Lw known r k fg cg keyWidth : Nat}
    (f : Bounded (1+r) k fg) (c : OptionCircuit (Lw+known) cg) :
    (descriptorCircuit (keyWidth := keyWidth) f c).gates ≤
      15+((Lw+known)*(2*k))*(3+fg)+GCProgramSerialization.serializationBound (Lw+known) r k fg cg := by
  rw [descriptorCircuit, Circuit.gates_comp, dataCircuit_gates]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_left f.property 3)) 15) (GCProgramSerialization.ordinaryGenerator_gates_le f c)
end NuSeal.EncodedKEEncryption
