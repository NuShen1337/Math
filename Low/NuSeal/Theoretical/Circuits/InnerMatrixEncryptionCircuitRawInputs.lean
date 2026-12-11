import Theoretical.Circuits.InnerMatrixEncryptionCircuit

set_option backward.isDefEq.respectTransparency false

/-! # Full ordinary public-key/message/original-encryption-tape input -/
noncomputable section
namespace NuSeal.InnerMatrixEncryptionCircuit
open NandArithmetic InnerMatrixScheme

abbrev RawPosition (c : Config) :=
  (PublicField c × Fin c.bq) ⊕ Unit ⊕
    (MaskField c × Fin c.residueWidth) ⊕ (ErrorField c × Fin c.noiseWidth)
def rawLength (c : Config) := Fintype.card (RawPosition c)
def rawWire (c : Config) (p : RawPosition c) : Fin (rawLength c) := Fintype.equivFin _ p

def rawMessageWire (c : Config) : Fin (rawLength c) := rawWire c (.inr (.inl ()))
def rawPublicWire (c : Config) (f : PublicField c) (b : Fin c.bq) : Fin (rawLength c) :=
  rawWire c (.inl (f,b))
def rawMaskWire (c : Config) (f : MaskField c) (b : Fin c.residueWidth) : Fin (rawLength c) :=
  rawWire c (.inr (.inr (.inl (f,b))))
def rawNoiseWire (c : Config) (f : ErrorField c) (b : Fin c.noiseWidth) : Fin (rawLength c) :=
  rawWire c (.inr (.inr (.inr (f,b))))

def publicValues (c : Config) (pk : PublicKey c) : PublicField c → ZMod c.q :=
  Sum.elim (Sum.elim (fun ij => pk.1.1 ij.1 ij.2) pk.1.2)
    (Sum.elim (fun ij => pk.2.1 ij.1 ij.2) pk.2.2)
def maskTapes (c : Config) (tape : EncryptionTape c) : MaskField c → Fin c.residueWidth → Bool :=
  Sum.elim tape.1.1 (Sum.elim (fun _ => tape.1.2.1) tape.1.2.2)
def errorTapes (c : Config) (tape : EncryptionTape c) : ErrorField c → NoiseTape c :=
  Sum.elim tape.2.1 (Sum.elim tape.2.2.1 (fun _ => tape.2.2.2))

/-- Every public field and every bit of the original random tape appears once. -/
def rawInput (c : Config) (pk : PublicKey c) (b : Bool) (tape : EncryptionTape c) :
    Fin (rawLength c) → Bool :=
  (Sum.elim (fun fb => KEStatementEncoding.encodeNat c.bq (publicValues c pk fb.1).val fb.2)
    (Sum.elim (fun _ => b)
      (Sum.elim (fun fb => maskTapes c tape fb.1 fb.2)
        (fun fb => errorTapes c tape fb.1 fb.2)))) ∘ (Fintype.equivFin (RawPosition c)).symm

@[simp] theorem rawInput_message (c : Config) (pk : PublicKey c) (b : Bool) (tape : EncryptionTape c) :
    rawInput c pk b tape (rawMessageWire c) = b := by
  simp only [rawInput, rawMessageWire, rawWire, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inr, Sum.elim_inl]

@[simp] theorem rawInput_public (c : Config) (pk : PublicKey c) (b : Bool) (tape : EncryptionTape c)
    (f : PublicField c) :
    rawInput c pk b tape ∘ rawPublicWire c f =
      KEStatementEncoding.encodeNat c.bq (publicValues c pk f).val := by
  funext i
  simp only [rawInput, rawPublicWire, rawWire, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl]

@[simp] theorem rawInput_mask (c : Config) (pk : PublicKey c) (b : Bool) (tape : EncryptionTape c)
    (f : MaskField c) : rawInput c pk b tape ∘ rawMaskWire c f = maskTapes c tape f := by
  funext i
  simp only [rawInput, rawMaskWire, rawWire, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inr, Sum.elim_inl]

@[simp] theorem rawInput_noise (c : Config) (pk : PublicKey c) (b : Bool) (tape : EncryptionTape c)
    (f : ErrorField c) : rawInput c pk b tape ∘ rawNoiseWire c f = errorTapes c tape f := by
  funext i
  simp only [rawInput, rawNoiseWire, rawWire, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inr]

/-- Mathematical interpretation of arbitrary raw public bits and full sampler tapes. -/
def rawValues (c : Config) (x : Fin (rawLength c) → Bool) : Field c → ZMod c.q :=
  Sum.elim (fun f => (wordValue (x ∘ rawPublicWire c f) : ZMod c.q))
    (Sum.elim (fun f => residue c (x ∘ rawMaskWire c f))
      (fun f => (sampleNoise c (x ∘ rawNoiseWire c f) : ZMod c.q)))

theorem rawValues_original (c : Config) (hc : c.Fits) (pk : PublicKey c) (b : Bool)
    (tape : EncryptionTape c) :
    rawValues c (rawInput c pk b tape) = inputFields c pk (parseEncryptionTape c tape) := by
  funext f
  rcases f with p | (r | e)
  · simp only [rawValues, Sum.elim_inl, rawInput_public,
      ← KEStatementEncoding.decodeNat_eq_wordValue, KEStatementEncoding.decodeNat_encodeNat]
    rw [Nat.mod_eq_of_lt ((ZMod.val_lt (publicValues c pk p)).trans_le
      hc), ZMod.natCast_zmod_val]
    rfl
  · simp only [rawValues, Sum.elim_inr, Sum.elim_inl, rawInput_mask]
    rcases r with i | (_ | i) <;> rfl
  · simp only [rawValues, Sum.elim_inr, rawInput_noise]
    rcases e with j | (j | _) <;> rfl

theorem rawLength_eq (c : Config) :
    rawLength c = (c.n*c.m+c.n*c.k+2*c.n)*c.bq+1+
      (2*c.n+1)*c.residueWidth+(c.m+c.k+1)*c.noiseWidth := by
  simp only [rawLength, RawPosition, PublicField, MaskField, ErrorField,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  ring

end NuSeal.InnerMatrixEncryptionCircuit
