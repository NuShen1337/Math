import Theoretical.Probability.InnerMatrixEncryptionCircuitSamplers
import Theoretical.Probability.Isolation

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Ordinary bit coordinates for the original public M key and complete tapes
The tape codec is an explicit bijection, preserving every original residue and
finite Gaussian-table tape bit. Public-key bits are ordinary runtime inputs.
-/
noncomputable section
namespace NuSeal.EncodedOriginalPayload
open InnerMatrixScheme InnerMatrixEncryptionCircuit FiniteRealLaw

abbrev Bits (n : Nat) := Fin n → Bool
abbrev PublicPosition (c : Config) := PublicField c × Fin c.bq
abbrev TapePosition (c : Config) :=
  (MaskField c × Fin c.residueWidth) ⊕ (ErrorField c × Fin c.noiseWidth)

def publicWidth (c : Config) := Fintype.card (PublicPosition c)
def tapeWidth (c : Config) := Fintype.card (TapePosition c)
def publicIndex (c : Config) : PublicPosition c → Fin (publicWidth c) := Fintype.equivFin _
def tapeIndex (c : Config) : TapePosition c → Fin (tapeWidth c) := Fintype.equivFin _

def encodePublic (c : Config) (pk : PublicKey c) : Bits (publicWidth c) :=
  fun i => let p := (Fintype.equivFin (PublicPosition c)).symm i
           KEStatementEncoding.encodeNat c.bq (publicValues c pk p.1).val p.2

@[simp] theorem encodePublic_index (c : Config) (pk : PublicKey c)
    (f : PublicField c) (j : Fin c.bq) :
    encodePublic c pk (publicIndex c (f,j)) =
      KEStatementEncoding.encodeNat c.bq (publicValues c pk f).val j := by
  simp [encodePublic, publicIndex]

/-- Decode one public coefficient from its ordinary fixed-width word. -/
def publicFieldValue (c : Config) (bits : Bits (publicWidth c)) (f : PublicField c) : ZMod c.q :=
  (KEStatementEncoding.decodeNat (fun j => bits (publicIndex c (f,j))) : ZMod c.q)

theorem publicFieldValue_encode (c : Config) (hc : c.Fits) (pk : PublicKey c)
    (f : PublicField c) : publicFieldValue c (encodePublic c pk) f = publicValues c pk f := by
  simp only [publicFieldValue, encodePublic_index, KEStatementEncoding.decodeNat_encodeNat]
  rw [Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le hc), ZMod.natCast_zmod_val]

/-- Accept all words modulo q; canonical encoded keys round-trip exactly. -/
def decodePublic (c : Config) (bits : Bits (publicWidth c)) : PublicKey c :=
  (((fun i j => publicFieldValue c bits (.inl (.inl (i,j)))),
    (fun i => publicFieldValue c bits (.inl (.inr i)))),
   ((fun i j => publicFieldValue c bits (.inr (.inl (i,j)))),
    (fun i => publicFieldValue c bits (.inr (.inr i)))))

theorem decodePublic_encodePublic (c : Config) (hc : c.Fits) (pk : PublicKey c) :
    decodePublic c (encodePublic c pk) = pk := by
  simp [decodePublic, publicFieldValue_encode c hc, publicValues]

theorem encodePublic_injective (c : Config) (hc : c.Fits) :
    Function.Injective (encodePublic c) := by
  intro p q h
  have he := congrArg (decodePublic c) h
  simpa only [decodePublic_encodePublic c hc] using he

def encodeTape (c : Config) (tape : EncryptionTape c) : Bits (tapeWidth c) :=
  (Sum.elim (fun p => maskTapes c tape p.1 p.2)
    (fun p => errorTapes c tape p.1 p.2)) ∘ (Fintype.equivFin (TapePosition c)).symm

@[simp] theorem encodeTape_mask (c : Config) (tape : EncryptionTape c)
    (f : MaskField c) (j : Fin c.residueWidth) :
    encodeTape c tape (tapeIndex c (.inl (f,j))) = maskTapes c tape f j := by
  simp [encodeTape, tapeIndex]

@[simp] theorem encodeTape_error (c : Config) (tape : EncryptionTape c)
    (f : ErrorField c) (j : Fin c.noiseWidth) :
    encodeTape c tape (tapeIndex c (.inr (f,j))) = errorTapes c tape f j := by
  simp [encodeTape, tapeIndex]

def decodeTape (c : Config) (bits : Bits (tapeWidth c)) : EncryptionTape c :=
  (((fun i j => bits (tapeIndex c (.inl (.inl i,j)))),
    (fun j => bits (tapeIndex c (.inl (.inr (.inl ()),j)))),
    (fun i j => bits (tapeIndex c (.inl (.inr (.inr i),j))))),
   ((fun i j => bits (tapeIndex c (.inr (.inl i,j)))),
    (fun i j => bits (tapeIndex c (.inr (.inr (.inl i),j)))),
    (fun j => bits (tapeIndex c (.inr (.inr (.inr ()),j))))))

@[simp] theorem decodeTape_encodeTape (c : Config) (tape : EncryptionTape c) :
    decodeTape c (encodeTape c tape) = tape := by
  simp [decodeTape, maskTapes, errorTapes]

@[simp] theorem encodeTape_decodeTape (c : Config) (bits : Bits (tapeWidth c)) :
    encodeTape c (decodeTape c bits) = bits := by
  funext i
  obtain ⟨p, rfl⟩ := (Fintype.equivFin (TapePosition c)).surjective i
  rcases p with ⟨f,j⟩ | ⟨f,j⟩
  · rcases f with f | (_ | f) <;> simp [encodeTape, maskTapes, decodeTape, tapeIndex]
  · rcases f with f | (f | _) <;> simp [encodeTape, errorTapes, decodeTape, tapeIndex]

/-- This bijection only rearranges bits; it never samples an ideal residue/noise law. -/
def tapeEquiv (c : Config) : Bits (tapeWidth c) ≃ EncryptionTape c where
  toFun := decodeTape c
  invFun := encodeTape c
  left_inv := encodeTape_decodeTape c
  right_inv := decodeTape_encodeTape c

@[simp] theorem tape_uniform (c : Config) :
    (uniform (Bits (tapeWidth c))).map (decodeTape c) = uniform (EncryptionTape c) :=
  uniform_map_equiv (tapeEquiv c)

def repeatedTapeWidth (c : Config) (R : Nat) := R * tapeWidth c

def encodeRepeatedTape (c : Config) (R : Nat) (tapes : RepeatedTape c R) :
    Bits (repeatedTapeWidth c R) :=
  fun i => encodeTape c (tapes (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

def decodeRepeatedTape (c : Config) (R : Nat) (bits : Bits (repeatedTapeWidth c R)) :
    RepeatedTape c R :=
  fun r => decodeTape c (fun j => bits (finProdFinEquiv (r,j)))

@[simp] theorem decodeRepeatedTape_encodeRepeatedTape (c : Config) (R : Nat)
    (tapes : RepeatedTape c R) : decodeRepeatedTape c R (encodeRepeatedTape c R tapes) = tapes := by
  funext r
  simp [decodeRepeatedTape, encodeRepeatedTape]

@[simp] theorem encodeRepeatedTape_decodeRepeatedTape (c : Config) (R : Nat)
    (bits : Bits (repeatedTapeWidth c R)) :
    encodeRepeatedTape c R (decodeRepeatedTape c R bits) = bits := by
  funext i
  obtain ⟨⟨r,j⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp [decodeRepeatedTape, encodeRepeatedTape]

def repeatedTapeEquiv (c : Config) (R : Nat) :
    Bits (repeatedTapeWidth c R) ≃ RepeatedTape c R where
  toFun := decodeRepeatedTape c R
  invFun := encodeRepeatedTape c R
  left_inv := encodeRepeatedTape_decodeRepeatedTape c R
  right_inv := decodeRepeatedTape_encodeRepeatedTape c R

/-- Complete independent original encryption tapes, including all finite biases. -/
theorem repeatedTape_uniform (c : Config) (R : Nat) :
    (uniform (Bits (repeatedTapeWidth c R))).map (decodeRepeatedTape c R) =
      uniform (RepeatedTape c R) := uniform_map_equiv (repeatedTapeEquiv c R)

theorem repeatedTape_uniform_independent (c : Config) (R : Nat) :
    (uniform (Bits (repeatedTapeWidth c R))).map (decodeRepeatedTape c R) =
      (uniform (EncryptionTape c)).iid R := by
  rw [repeatedTape_uniform, repeatedTape_independent]

theorem publicWidth_eq (c : Config) :
    publicWidth c = (c.n*c.m+c.n*c.k+2*c.n)*c.bq := by
  simp only [publicWidth, PublicPosition, PublicField,
    Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  ring

theorem tapeWidth_eq (c : Config) :
    tapeWidth c = (2*c.n+1)*c.residueWidth+(c.m+c.k+1)*c.noiseWidth := by
  simp only [tapeWidth, TapePosition, MaskField, ErrorField,
    Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  ring

end NuSeal.EncodedOriginalPayload
