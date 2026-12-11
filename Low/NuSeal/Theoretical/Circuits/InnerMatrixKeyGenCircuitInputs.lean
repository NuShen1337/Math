import Theoretical.Circuits.InnerMatrixEncryptionTM2Checks
import Theoretical.Probability.FixedWeightTM2Family

/-! # Dynamic G,t and the complete original key-generation tape -/
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.InnerMatrixKeyGenCircuit
open NandArithmetic InnerMatrixScheme
open InnerMatrixEncryptionCircuit

abbrev GTField (c : Config) := (Fin c.n × Fin c.k) ⊕ Fin c.n
abbrev Position (c : Config) := (GTField c × Fin c.bq) ⊕
  ((Fin c.n × Fin c.m) × Fin c.residueWidth) ⊕ Fin c.rankWidth

def inputLength (c : Config) := Fintype.card (Position c)
def wire (c : Config) (p : Position c) : Fin (inputLength c) := Fintype.equivFin _ p

def gtWire (c : Config) (f : GTField c) (b : Fin c.bq) : Fin (inputLength c) := wire c (.inl (f,b))
def aWire (c : Config) (i : Fin c.n) (j : Fin c.m) (b : Fin c.residueWidth) : Fin (inputLength c) :=
  wire c (.inr (.inl ((i,j),b)))
def rankWire (c : Config) (b : Fin c.rankWidth) : Fin (inputLength c) := wire c (.inr (.inr b))
def seed (c : Config) (hn : 0 < c.n) : Fin (inputLength c) :=
  rankWire c ⟨0, FixedWeightCircuit.rankWidth_pos c hn⟩

def gtValues (c : Config) (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q))
    (t : Fin c.n → ZMod c.q) : GTField c → ZMod c.q := Sum.elim (fun ij => G ij.1 ij.2) t

def rawInput (c : Config) (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q))
    (t : Fin c.n → ZMod c.q) (tape : KeyTape c) : Fin (inputLength c) → Bool :=
  (Sum.elim (fun fb => KEStatementEncoding.encodeNat c.bq (gtValues c G t fb.1).val fb.2)
    (Sum.elim (fun ijb => tape.1 ijb.1.1 ijb.1.2 ijb.2) tape.2)) ∘
      (Fintype.equivFin (Position c)).symm

@[simp] theorem rawInput_gt (c : Config) (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q))
    (t : Fin c.n → ZMod c.q) (tape : KeyTape c) (f : GTField c) :
    rawInput c G t tape ∘ gtWire c f = KEStatementEncoding.encodeNat c.bq (gtValues c G t f).val := by
  funext b
  simp only [rawInput, gtWire, wire, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

@[simp] theorem rawInput_a (c : Config) (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q))
    (t : Fin c.n → ZMod c.q) (tape : KeyTape c) (i : Fin c.n) (j : Fin c.m) :
    rawInput c G t tape ∘ aWire c i j = tape.1 i j := by
  funext b
  simp only [rawInput, aWire, wire, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, Sum.elim_inl]

@[simp] theorem rawInput_rank (c : Config) (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q))
    (t : Fin c.n → ZMod c.q) (tape : KeyTape c) : rawInput c G t tape ∘ rankWire c = tape.2 := by
  funext b
  simp only [rawInput, rankWire, wire, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

def gtValue (c : Config) (x : Fin (inputLength c) → Bool) (f : GTField c) : ZMod c.q :=
  (wordValue (x ∘ gtWire c f) : ZMod c.q)
def decodeTape (c : Config) (x : Fin (inputLength c) → Bool) : KeyTape c :=
  ((fun i j => x ∘ aWire c i j), x ∘ rankWire c)
def decodeG (c : Config) (x : Fin (inputLength c) → Bool) : Matrix (Fin c.n) (Fin c.k) (ZMod c.q) :=
  fun i j => gtValue c x (.inl (i,j))
def decodeT (c : Config) (x : Fin (inputLength c) → Bool) : Fin c.n → ZMod c.q :=
  fun i => gtValue c x (.inr i)

@[simp] theorem decodeTape_original (c : Config) (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q))
    (t : Fin c.n → ZMod c.q) (tape : KeyTape c) : decodeTape c (rawInput c G t tape) = tape := by
  simp [decodeTape]

@[simp] theorem gtValue_original (c : Config) (hc : c.Fits)
    (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q)) (t : Fin c.n → ZMod c.q)
    (tape : KeyTape c) (f : GTField c) : gtValue c (rawInput c G t tape) f = gtValues c G t f := by
  rw [gtValue, rawInput_gt, ← KEStatementEncoding.decodeNat_eq_wordValue,
    KEStatementEncoding.decodeNat_encodeNat, Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le hc),
    ZMod.natCast_zmod_val]

@[simp] theorem decodeG_original (c : Config) (hc : c.Fits)
    (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q)) (t : Fin c.n → ZMod c.q) (tape : KeyTape c) :
    decodeG c (rawInput c G t tape) = G := by funext i j; simp [decodeG, gtValue_original c hc, gtValues]

@[simp] theorem decodeT_original (c : Config) (hc : c.Fits)
    (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q)) (t : Fin c.n → ZMod c.q) (tape : KeyTape c) :
    decodeT c (rawInput c G t tape) = t := by funext i; simp [decodeT, gtValue_original c hc, gtValues]

def publicCount (c : Config) := Fintype.card (PublicField c)
def outputLength (c : Config) := publicCount c*c.bq+c.m

def outputBits (c : Config) (result : PublicKey c × (Fin c.m → Bool)) : Fin (outputLength c) → Bool :=
  Fin.append (fun p => KEStatementEncoding.encodeNat c.bq
    (publicValues c result.1 ((Fintype.equivFin (PublicField c)).symm (finProdFinEquiv.symm p).1)).val
      (finProdFinEquiv.symm p).2) result.2

def outputPublicWire (c : Config) (f : PublicField c) (b : Fin c.bq) : Fin (outputLength c) :=
  (finProdFinEquiv ((Fintype.equivFin (PublicField c)) f,b)).castAdd c.m

theorem outputBits_public (c : Config) (result : PublicKey c × (Fin c.m → Bool)) (f : PublicField c) :
    outputBits c result ∘ outputPublicWire c f = KEStatementEncoding.encodeNat c.bq (publicValues c result.1 f).val := by
  funext b
  simp only [outputBits, outputPublicWire, Function.comp_apply, Fin.append_left]
  change KEStatementEncoding.encodeNat c.bq
    (publicValues c result.1 ((Fintype.equivFin (PublicField c)).symm
      (finProdFinEquiv.symm (finProdFinEquiv ((Fintype.equivFin (PublicField c)) f,b))).1)).val
        (finProdFinEquiv.symm (finProdFinEquiv ((Fintype.equivFin (PublicField c)) f,b))).2 = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem inputLength_eq (c : Config) :
    inputLength c = (c.n*c.k+c.n)*c.bq + c.n*c.m*c.residueWidth + c.rankWidth := by
  simp [inputLength, Position, GTField]
  omega

theorem outputLength_eq (c : Config) :
    outputLength c = (c.n*c.m+c.n*c.k+2*c.n)*c.bq+c.m := by
  simp only [outputLength, publicCount, PublicField, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin]
  ring

end NuSeal.InnerMatrixKeyGenCircuit
