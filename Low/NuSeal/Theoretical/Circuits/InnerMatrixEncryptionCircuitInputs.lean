import Theoretical.Circuits.InnerMatrixEncryptionCircuitArithmetic
import Theoretical.Encryption.InnerMatrixSchemePayload
import Theoretical.Circuits.KESelectorCircuit

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Ordinary dynamic inputs for the inner-encryption arithmetic stage

The public key, mask residues, error residues and message are input bits. No
key-dependent circuit is constructed. Error words represent their residues
modulo q; converting the original signed-noise sampler output to these words
and composing the complete raw-tape sampler is a separate stage.
-/
noncomputable section
namespace NuSeal.InnerMatrixEncryptionCircuit
open NandArithmetic InnerMatrixScheme

abbrev PublicField (c : Config) :=
  ((Fin c.n × Fin c.m) ⊕ Fin c.n) ⊕ ((Fin c.n × Fin c.k) ⊕ Fin c.n)
abbrev MaskField (c : Config) := Fin c.n ⊕ Unit ⊕ Fin c.n
abbrev ErrorField (c : Config) := Fin c.m ⊕ Fin c.k ⊕ Unit
abbrev Field (c : Config) := PublicField c ⊕ MaskField c ⊕ ErrorField c

def aField (c : Config) (i : Fin c.n) (j : Fin c.m) : Field c := .inl (.inl (.inl (i,j)))
def alField (c : Config) (i : Fin c.n) : Field c := .inl (.inl (.inr i))
def gField (c : Config) (i : Fin c.n) (j : Fin c.k) : Field c := .inl (.inr (.inl (i,j)))
def tgField (c : Config) (i : Fin c.n) : Field c := .inl (.inr (.inr i))
def raField (c : Config) (i : Fin c.n) : Field c := .inr (.inl (.inl i))
def rwField (c : Config) : Field c := .inr (.inl (.inr (.inl ())))
def rgField (c : Config) (i : Fin c.n) : Field c := .inr (.inl (.inr (.inr i)))
def eaField (c : Config) (j : Fin c.m) : Field c := .inr (.inr (.inl j))
def egField (c : Config) (j : Fin c.k) : Field c := .inr (.inr (.inr (.inl j)))
def e0Field (c : Config) : Field c := .inr (.inr (.inr (.inr ())))

def fieldCount (c : Config) : Nat := Fintype.card (Field c)
def inputLength (c : Config) : Nat := fieldCount c * (c.bq+1) + 1

theorem fieldCount_eq (c : Config) :
    fieldCount c = c.n*c.m + c.n*c.k + 4*c.n + c.m + c.k + 2 := by
  simp [fieldCount, Field, PublicField, MaskField, ErrorField]
  omega

def fieldWire (c : Config) (f : Field c) (b : Fin (c.bq+1)) : Fin (inputLength c) :=
  (finProdFinEquiv ((Fintype.equivFin (Field c)) f,b)).castSucc

def messageWire (c : Config) : Fin (inputLength c) := Fin.last _

def encodeInput (c : Config) (values : Field c → ZMod c.q) (b : Bool) :
    Fin (inputLength c) → Bool :=
  Fin.lastCases b (fun p => KEStatementEncoding.encodeNat (c.bq+1)
    (values ((Fintype.equivFin (Field c)).symm (finProdFinEquiv.symm p).1)).val
      (finProdFinEquiv.symm p).2)

def inputValue (c : Config) (x : Fin (inputLength c) → Bool) (f : Field c) : ZMod c.q :=
  (wordValue (x ∘ fieldWire c f) : ZMod c.q)

@[simp] theorem encodeInput_message (c : Config) (values : Field c → ZMod c.q) (b : Bool) :
    encodeInput c values b (messageWire c) = b := by simp [encodeInput, messageWire]

@[simp] theorem encodeInput_field (c : Config) (values : Field c → ZMod c.q) (b : Bool)
    (f : Field c) :
    encodeInput c values b ∘ fieldWire c f = KEStatementEncoding.encodeNat (c.bq+1) (values f).val := by
  funext j
  simp only [Function.comp_apply, encodeInput, fieldWire, Fin.lastCases_castSucc]
  change KEStatementEncoding.encodeNat (c.bq+1)
    (values ((Fintype.equivFin (Field c)).symm
      ((finProdFinEquiv.symm (finProdFinEquiv ((Fintype.equivFin (Field c)) f,j))).1))).val
      ((finProdFinEquiv.symm (finProdFinEquiv ((Fintype.equivFin (Field c)) f,j))).2) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp] theorem inputValue_encode (c : Config) (hc : c.Fits)
    (values : Field c → ZMod c.q) (b : Bool) (f : Field c) :
    inputValue c (encodeInput c values b) f = values f := by
  rw [inputValue, encodeInput_field, ← KEStatementEncoding.decodeNat_eq_wordValue,
    KEStatementEncoding.decodeNat_encodeNat,
    Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le (hc.trans (by simp [pow_succ]))),
    ZMod.natCast_zmod_val]

/-- The public-key decoder accepts every ordinary bit pattern modulo q. -/
def decodePublicKey (c : Config) (v : Field c → ZMod c.q) : PublicKey c :=
  (((fun i j => v (aField c i j)), (fun i => v (alField c i))),
   ((fun i j => v (gField c i j)), (fun i => v (tgField c i))))

/-- Any integer representatives are equivalent in encryption; these are canonical. -/
def decodeRandomness (c : Config) (v : Field c → ZMod c.q) : Randomness c :=
  (((fun i => v (raField c i)), v (rwField c), (fun i => v (rgField c i))),
   ((fun j => ((v (eaField c j)).val : Int)), (fun j => ((v (egField c j)).val : Int)),
     ((v (e0Field c)).val : Int)))

def inputFields (c : Config) (pk : PublicKey c) (r : Randomness c) : Field c → ZMod c.q :=
  Sum.elim
    (Sum.elim (Sum.elim (fun ij => pk.1.1 ij.1 ij.2) pk.1.2)
      (Sum.elim (fun ij => pk.2.1 ij.1 ij.2) pk.2.2))
    (Sum.elim (Sum.elim r.1.1 (Sum.elim (fun _ => r.1.2.1) r.1.2.2))
      (Sum.elim (fun j => (r.2.1 j : ZMod c.q))
        (Sum.elim (fun j => (r.2.2.1 j : ZMod c.q)) (fun _ => (r.2.2.2 : ZMod c.q)))))

@[simp] theorem decodePublicKey_inputFields (c : Config) (pk : PublicKey c) (r : Randomness c) :
    decodePublicKey c (inputFields c pk r) = pk := rfl

theorem encrypt_decode_inputFields (c : Config) (pk : PublicKey c) (r : Randomness c) (b : Bool) :
    encrypt c (decodePublicKey c (inputFields c pk r)) b
      (decodeRandomness c (inputFields c pk r)) = encrypt c pk b r := by
  rw [decodePublicKey_inputFields]
  simp [encrypt, decodeRandomness, inputFields, raField, rwField, rgField, eaField, egField, e0Field]

/-- Pinned constants are internal; all other words come from the ordinary input. -/
def fieldWord (c : Config) (f : Field c) : Circuit (inputLength c+2) (c.bq+1) :=
  Circuit.select (fun b => (fieldWire c f b).castAdd 2)

@[simp] theorem fieldWord_gates (c : Config) (f : Field c) : (fieldWord c f).gates = 0 := rfl

@[simp] theorem fieldWord_cast (c : Config) (f : Field c) (x : Fin (inputLength c) → Bool) :
    (wordValue ((fieldWord c f).eval (KESelectorCircuit.pinned x)) : ZMod c.q) = inputValue c x f := by
  apply congrArg (fun a => (wordValue a : ZMod c.q))
  funext b
  simp [fieldWord]

def fixedWord (c : Config) (v : Nat) : Circuit (inputLength c+2) (c.bq+1) :=
  constantWord (KESelectorCircuit.one (inputLength c)) c.bq c.q v

@[simp] theorem fixedWord_gates (c : Config) (v : Nat) : (fixedWord c v).gates = 1 := by simp [fixedWord]

@[simp] theorem fixedWord_cast (c : Config) (hc : c.Fits) (v : Nat)
    (x : Fin (inputLength c) → Bool) :
    (wordValue ((fixedWord c v).eval (KESelectorCircuit.pinned x)) : ZMod c.q) = (v : ZMod c.q) :=
  constantWord_cast _ _ _ _ _ (KESelectorCircuit.pinned_one x) c.q_pos hc

def messageWord (c : Config) : Circuit (inputLength c+2) (c.bq+1) :=
  bitWord (KESelectorCircuit.zero (inputLength c)) ((messageWire c).castAdd 2) c.bq

@[simp] theorem messageWord_gates (c : Config) : (messageWord c).gates = 0 := rfl

@[simp] theorem messageWord_cast (c : Config) (x : Fin (inputLength c) → Bool) :
    (wordValue ((messageWord c).eval (KESelectorCircuit.pinned x)) : ZMod c.q) =
      bitScalar c (x (messageWire c)) := by
  rw [messageWord, bitWord_value _ _ _ _ (KESelectorCircuit.pinned_zero x), KESelectorCircuit.pinned_left]
  cases x (messageWire c) <;> simp [bitValue, bitScalar]

end NuSeal.InnerMatrixEncryptionCircuit
