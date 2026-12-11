import Theoretical.Primitives.EncodedKEEncryption

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Physical receiver-hybrid preparation. The challenged image remains an input
word. Input advice, hidden tapes, masks and selected tapes all have bit slots. -/
namespace NuSeal.EncodedKEHybridReceiver
open NandArithmetic GarblingCircuit
open scoped BigOperators

abbrev freshLength (a r : Nat) := EncodedKEEncryption.freshLength a r
abbrev inputLength (a r k : Nat) := 1+(k+(a+freshLength a r))
def seed (a r k : Nat) : Fin (inputLength a r k) := ⟨0, by simp [inputLength]⟩
def challengeSlot {a r k : Nat} (i : Fin k) : Fin (inputLength a r k) :=
  (i.castAdd (a+freshLength a r)).natAdd 1
def inputSlot {a r k : Nat} (i : Fin a) : Fin (inputLength a r k) :=
  ((i.castAdd (freshLength a r)).natAdd k).natAdd 1
def freshSlot {a r k : Nat} (i : Fin (freshLength a r)) : Fin (inputLength a r k) :=
  ((i.natAdd a).natAdd k).natAdd 1
def maskSlot {a r k : Nat} (i : Fin a) : Fin (inputLength a r k) :=
  freshSlot (i.castAdd (a*(2*r)))
def tapeSlot {a r k : Nat} (i : Fin a) (b : Bool) (t : Fin r) : Fin (inputLength a r k) :=
  freshSlot ((finProdFinEquiv (i,finProdFinEquiv ((if b then (1 : Fin 2) else 0),t))).natAdd a)
def readChallenge {a r k : Nat} (v : Bits (inputLength a r k)) : Bits k := v ∘ challengeSlot
def readInput {a r k : Nat} (v : Bits (inputLength a r k)) : Bits a := v ∘ inputSlot
def readMask {a r k : Nat} (v : Bits (inputLength a r k)) : Bits a := v ∘ maskSlot
def readTape {a r k : Nat} (v : Bits (inputLength a r k)) (b : Bool) : Fin a → Bits r :=
  fun i => v ∘ tapeSlot i b
def packInput {a r k : Nat} (challenge : Bits k) (input : Bits a) (fresh : Bits (freshLength a r)) :
    Bits (inputLength a r k) :=
  Fin.append (fun _ : Fin 1 => true) (Fin.append challenge (Fin.append input fresh))
@[simp] theorem readChallenge_packInput {a r k : Nat} (challenge : Bits k) (input : Bits a)
    (fresh : Bits (freshLength a r)) : readChallenge (packInput challenge input fresh) = challenge := by
  funext i; simp [readChallenge, packInput, challengeSlot]
@[simp] theorem readInput_packInput {a r k : Nat} (challenge : Bits k) (input : Bits a)
    (fresh : Bits (freshLength a r)) : readInput (packInput challenge input fresh) = input := by
  funext i; simp [readInput, packInput, inputSlot]
@[simp] theorem readMask_packInput {a r k : Nat} (challenge : Bits k) (input : Bits a)
    (fresh : Bits (freshLength a r)) : readMask (packInput challenge input fresh) =
      EncodedKEEncryptionLaw.freshMask fresh := by
  funext i; simp [readMask, packInput, maskSlot, freshSlot,
    EncodedKEEncryptionLaw.freshMask]
@[simp] theorem readTape_packInput {a r k : Nat} (challenge : Bits k) (input : Bits a)
    (fresh : Bits (freshLength a r)) (b : Bool) : readTape (packInput challenge input fresh) b =
      fun i => EncodedKEEncryptionLaw.freshTapes fresh i b := by
  funext i t; simp [readTape, packInput, tapeSlot, freshSlot,
    EncodedKEEncryptionLaw.freshTapes]

def constant {a r k width : Nat} (b : Bool) : Circuit (inputLength a r k) width :=
  (KESelectorCircuit.constants (seed a r k)).mapOutput (fun _ => if b then (1 : Fin 2) else 0)
@[simp] theorem constant_eval {a r k width : Nat} (b : Bool) (v : Bits (inputLength a r k)) :
    (constant (width := width) b).eval v = fun _ => b := by
  funext i; cases b <;> simp [constant]
@[simp] theorem constant_gates {a r k width : Nat} (b : Bool) :
    (constant (a := a) (r := r) (k := k) (width := width) b).gates = 3 := by simp [constant]

def firstCircuit {a r k fg : Nat} (f : Bounded (1+r) k fg) (i : Fin a) (choice tape : Bool) :
    Circuit (inputLength a r k) k :=
  ((constant (width := 1) choice).fanout (Circuit.select (tapeSlot i tape))).comp f.val
@[simp] theorem firstCircuit_eval {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (i : Fin a) (choice tape : Bool) (v : Bits (inputLength a r k)) :
    (firstCircuit f i choice tape).eval v = first f choice (readTape v tape i) := by
  simp only [firstCircuit, Circuit.eval_comp, Circuit.eval_fanout, constant_eval, Circuit.eval_select]
  rfl
@[simp] theorem firstCircuit_gates {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (i : Fin a) (choice tape : Bool) : (firstCircuit f i choice tape).gates = 3+f.val.gates := by
  simp [firstCircuit]

def hiddenCircuit {a r k fg : Nat} (f : Bounded (1+r) k fg) (j i : Fin a) :
    Circuit (inputLength a r k) k :=
  if i = j then Circuit.select challengeSlot else firstCircuit f i (decide (i.val < j.val)) false
@[simp] theorem hiddenCircuit_eval {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (j i : Fin a) (v : Bits (inputLength a r k)) :
    (hiddenCircuit f j i).eval v =
      Function.update (fun i => Garbling.hiddenEncoder (first f) j.val i (readTape v false i))
        j (readChallenge v) i := by
  by_cases h : i = j
  · subst i; simp [hiddenCircuit, readChallenge]
  · simp [hiddenCircuit, h, Garbling.hiddenEncoder]

def imageBitCircuit {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (j i : Fin a) (b : Bool) (t : Fin k) : Circuit (inputLength a r k) 1 :=
  ((Circuit.select (fun _ : Fin 1 => inputSlot i)).fanout
    (((if b then firstCircuit f i false true else hiddenCircuit f j i).mapOutput (fun _ : Fin 1 => t)).fanout
      ((if b then hiddenCircuit f j i else firstCircuit f i false true).mapOutput (fun _ : Fin 1 => t)))).comp Circuit.mux

theorem imageBitCircuit_eval {a r k fg : Nat} (f : Bounded (1+r) k fg)
    (j i : Fin a) (b : Bool) (t : Fin k) (v : Bits (inputLength a r k)) :
    (imageBitCircuit f j i b t).eval v 0 =
      Garbling.embedImages (first f) (readInput v) (readTape v true)
        (Function.update (fun i => Garbling.hiddenEncoder (first f) j.val i (readTape v false i))
          j (readChallenge v)) i b t := by
  cases b <;> cases h : readInput v i <;>
    simp [imageBitCircuit, Garbling.embedImages, Circuit.eval_mux, Fin.append,
      Fin.addCases, Function.comp_def, readInput] at h ⊢ <;> simp [h]

def imagesCircuit {a r k fg : Nat} (f : Bounded (1+r) k fg) (j : Fin a) :
    Circuit (inputLength a r k) (a*(2*k)) :=
  Circuit.bundle fun p => imageBitCircuit f j (finProdFinEquiv.symm p).1
    ((finProdFinEquiv.symm (finProdFinEquiv.symm p).2).1.val == 1)
    (finProdFinEquiv.symm (finProdFinEquiv.symm p).2).2

def dataCircuit {a r k fg : Nat} (f : Bounded (1+r) k fg) (j : Fin a) :
    Circuit (inputLength a r k) (GCProgramSerialization.dataLength a r k) :=
  (constant (width := 1) true).fanout ((Circuit.select maskSlot).fanout
    ((imagesCircuit f j).fanout ((constant (width := a) false).fanout
      ((constant (width := a*r) false).fanout
        ((constant (width := 2) false).fanout (constant (width := a) false))))))

theorem dataCircuit_eval {a r k fg : Nat} (f : Bounded (1+r) k fg) (j : Fin a)
    (v : Bits (inputLength a r k)) :
    (dataCircuit f j).eval v = GCProgramSerialization.dataBits true (readMask v)
      (Garbling.embedImages (first f) (readInput v) (readTape v true)
        (Function.update (fun i => Garbling.hiddenEncoder (first f) j.val i (readTape v false i))
          j (readChallenge v)))
      (fun _ => false) (fun _ _ => false) none (fun _ => false) := by
  have hi : (imagesCircuit f j).eval v = fun p =>
      Garbling.embedImages (first f) (readInput v) (readTape v true)
        (Function.update (fun i => Garbling.hiddenEncoder (first f) j.val i (readTape v false i))
          j (readChallenge v)) (finProdFinEquiv.symm p).1
        ((finProdFinEquiv.symm (finProdFinEquiv.symm p).2).1.val == 1)
        (finProdFinEquiv.symm (finProdFinEquiv.symm p).2).2 := by
    funext p; simp [imagesCircuit, imageBitCircuit_eval]
  simp only [dataCircuit, Circuit.eval_fanout, constant_eval, Circuit.eval_select, hi]
  rfl

def descriptorCircuit {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit a cg) (j : Fin a) :
    Circuit (inputLength a r k) (descriptionLength a r k 2 fg cg) :=
  (dataCircuit f j).comp (GCProgramSerialization.generator
    (GCProgramSerialization.ordinaryControls a r k) (GCProgramSerialization.dataSeed a r k) f c)

theorem descriptorCircuit_exact {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit a cg) (j : Fin a) (v : Bits (inputLength a r k)) :
    (descriptorCircuit f c j).eval v = description (optionCode f
      (.image c (readMask v) (Garbling.embedImages (first f) (readInput v) (readTape v true)
        (Function.update (fun i => Garbling.hiddenEncoder (first f) j.val i (readTape v false i))
          j (readChallenge v))))) := by
  rw [descriptorCircuit, Circuit.eval_comp, dataCircuit_eval, GCProgramSerialization.ordinaryGenerator_exact]
  rfl

def labelCircuit {a r k : Nat} (i : Fin a) : Circuit (inputLength a r k) (1+r) :=
  ((Circuit.select (fun t : Fin 2 => if t = 0 then inputSlot i else maskSlot i)).comp Circuit.xor).fanout
    (Circuit.select (tapeSlot i true))
theorem labelCircuit_eval {a r k : Nat} (i : Fin a) (v : Bits (inputLength a r k)) :
    (labelCircuit i).eval v = KE.encodeLabel (Garbling.selectedLabels
      (FiniteRealLaw.xorMask (readInput v) (readMask v)) (readTape v true) i) := by
  rw [EncodedKEEncryption.encodeLabel_eq_append]
  simp only [labelCircuit, Circuit.eval_fanout, Circuit.eval_comp, Circuit.eval_select]
  apply congrArg₂ Fin.append
  · funext j
    simp [Function.comp_def, readInput, readMask, Garbling.selectedLabels, FiniteRealLaw.xorMask]
  · rfl

def labelsCircuit (a r k : Nat) : Circuit (inputLength a r k) (a*(1+r)) :=
  Circuit.bundle fun p => (labelCircuit (finProdFinEquiv.symm p).1).mapOutput
    (fun _ => (finProdFinEquiv.symm p).2)
theorem labelsCircuit_eval {a r k : Nat} (v : Bits (inputLength a r k)) :
    (labelsCircuit a r k).eval v = EncodedKEEncryption.encodeKnownLabels
      (Garbling.selectedLabels (FiniteRealLaw.xorMask (readInput v) (readMask v)) (readTape v true)) := by
  funext p; simp [labelsCircuit, labelCircuit_eval, EncodedKEEncryption.encodeKnownLabels]

def prepareCircuit {a r k fg cg : Nat} (f : Bounded (1+r) k fg) (c : OptionCircuit a cg)
    (j : Fin a) : Circuit (inputLength a r k) (descriptionLength a r k 2 fg cg+a*(1+r)) :=
  (descriptorCircuit f c j).fanout (labelsCircuit a r k)

theorem prepareCircuit_exact {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit a cg) (j : Fin a) (v : Bits (inputLength a r k)) :
    (prepareCircuit f c j).eval v = Fin.append
      (description (optionCode f (.image c (readMask v)
        (Garbling.embedImages (first f) (readInput v) (readTape v true)
          (Function.update (fun i => Garbling.hiddenEncoder (first f) j.val i (readTape v false i))
            j (readChallenge v))))))
      (EncodedKEEncryption.encodeKnownLabels
        (Garbling.selectedLabels (FiniteRealLaw.xorMask (readInput v) (readMask v)) (readTape v true))) := by
  simp [prepareCircuit, descriptorCircuit_exact, labelsCircuit_eval]
end NuSeal.EncodedKEHybridReceiver
