import Theoretical.Primitives.KEWitnessEncoding

set_option backward.isDefEq.respectTransparency false

/-!
# A fixed-width raw KE statement format (§6.1)

The paper leaves the bit layout to the implementation. Version 1 here uses
five unsigned little-endian header slots `[1, rows, coefficients, q, radius]`,
then every matrix entry in row-major order, then every target entry. All slots
have the same public width `clog 2 (rows + coefficients + q + radius + 2)`.
Version 1 fixes this ordering, unsigned canonical residues in `[0,q)`, the
sign/magnitude witness convention of `KEWitnessEncoding`, its trailing guard,
and zero padding. No hidden or omitted statement fields are supplied by a
correctness certificate. Parsing is total; validity is a separate Boolean.
-/
namespace NuSeal.KEStatementEncoding
open KEWitnessEncoding
open scoped BigOperators

/-- Public expected dimensions and arithmetic parameters; no proof fields. -/
structure Layout where
  rows : Nat
  coefficients : Nat
  q : Nat
  radius : Nat
  deriving DecidableEq

def fieldWidth (p : Layout) : Nat :=
  Nat.clog 2 (p.rows + p.coefficients + p.q + p.radius + 2)
def entryCount (p : Layout) : Nat := p.rows * p.coefficients + p.rows
def fieldCount (p : Layout) : Nat := 5 + entryCount p
def rawLength (p : Layout) : Nat := fieldCount p * fieldWidth p
abbrev Raw (p : Layout) := Fin (rawLength p) → Bool
abbrev StatementBits (kappa : Nat) := Fin kappa → Bool

def encodeNat (width x : Nat) : Fin width → Bool :=
  fun j => (BitVec.ofNat width x).getLsbD j.val

def decodeNat {width : Nat} (x : Fin width → Bool) : Nat :=
  (BitVec.ofBoolListLE (List.ofFn x)).toNat

theorem decodeNat_lt {width : Nat} (x : Fin width → Bool) :
    decodeNat x < 2 ^ width := by
  simpa only [decodeNat, List.length_ofFn] using
    (BitVec.ofBoolListLE (List.ofFn x)).isLt

@[simp] theorem decodeNat_encodeNat (width x : Nat) :
    decodeNat (encodeNat width x) = x % 2 ^ width := by
  unfold decodeNat
  have h : BitVec.ofBoolListLE (List.ofFn (encodeNat width x)) =
      (BitVec.ofNat width x).cast (List.length_ofFn.symm) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hj' : j < width := by simpa using hj
    rw [BitVec.getLsbD_ofBoolListLE]
    simp only [BitVec.getLsbD_cast]
    simp [encodeNat, List.getD_eq_getElem?_getD, hj']
  rw [h]
  simp

@[simp] theorem encodeNat_decodeNat {width : Nat} (x : Fin width → Bool) :
    encodeNat width (decodeNat x) = x := by
  funext j
  simp only [encodeNat, BitVec.getLsbD_ofNat, j.isLt, decide_true, Bool.true_and]
  change (BitVec.ofBoolListLE (List.ofFn x)).getLsbD j.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD, j.isLt]

def bitIndex {p : Layout} (field : Fin (fieldCount p)) (bit : Fin (fieldWidth p)) :
    Fin (rawLength p) := finProdFinEquiv (field, bit)

theorem bitIndex_val {p : Layout} (field : Fin (fieldCount p))
    (bit : Fin (fieldWidth p)) :
    (bitIndex field bit).val = field.val * fieldWidth p + bit.val := by
  simp [bitIndex, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

def fieldBits {p : Layout} (raw : Raw p) (i : Fin (fieldCount p)) :
    Fin (fieldWidth p) → Bool := fun j => raw (bitIndex i j)
def readField {p : Layout} (raw : Raw p) (i : Fin (fieldCount p)) : Nat :=
  decodeNat (fieldBits raw i)

def packFields (p : Layout) (v : Fin (fieldCount p) → Nat) : Raw p :=
  fun i => encodeNat (fieldWidth p) (v (finProdFinEquiv.symm i).1)
    (finProdFinEquiv.symm i).2

@[simp] theorem fieldBits_packFields (p : Layout) (v : Fin (fieldCount p) → Nat)
    (i : Fin (fieldCount p)) :
    fieldBits (packFields p v) i = encodeNat (fieldWidth p) (v i) := by
  funext j
  simp [fieldBits, packFields, bitIndex]

@[simp] theorem readField_packFields (p : Layout) (v : Fin (fieldCount p) → Nat)
    (i : Fin (fieldCount p)) :
    readField (packFields p v) i = v i % 2 ^ fieldWidth p := by
  simp [readField]

theorem packFields_readField {p : Layout} (raw : Raw p) :
    packFields p (readField raw) = raw := by
  funext i
  obtain ⟨⟨field, bit⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [packFields, Equiv.symm_apply_apply]
  rw [readField, encodeNat_decodeNat]
  rfl

def headerField (p : Layout) (i : Fin 5) : Fin (fieldCount p) :=
  i.castAdd (entryCount p)
def matrixField {p : Layout} (i : Fin p.rows) (j : Fin p.coefficients) :
    Fin (fieldCount p) := ((finProdFinEquiv (i, j)).castAdd p.rows).natAdd 5
def targetField {p : Layout} (i : Fin p.rows) : Fin (fieldCount p) :=
  (i.natAdd (p.rows * p.coefficients)).natAdd 5

def expectedHeader (p : Layout) : Fin 5 → Nat :=
  ![1, p.rows, p.coefficients, p.q, p.radius]

/-- Header constants and all possible canonical residues fit their slots. -/
theorem public_bound (p : Layout) :
    p.rows + p.coefficients + p.q + p.radius + 1 < 2 ^ fieldWidth p := by
  have h := Nat.le_pow_clog (by decide : 1 < 2)
    (p.rows + p.coefficients + p.q + p.radius + 2)
  unfold fieldWidth
  omega

theorem expectedHeader_lt (p : Layout) (i : Fin 5) :
    expectedHeader p i < 2 ^ fieldWidth p := by
  have h := public_bound p
  fin_cases i <;> dsimp [expectedHeader] <;> omega

def residue (q : Nat) (x : Int) : Nat := (x % (q : Int)).toNat

theorem residue_lt {q : Nat} (hq : 0 < q) (x : Int) : residue q x < q := by
  have hn := Int.emod_nonneg x (by omega : (q : Int) ≠ 0)
  have hl := Int.emod_lt_of_pos x (by omega : (0 : Int) < q)
  unfold residue
  omega

theorem residue_cast {q : Nat} (hq : 0 < q) (x : Int) :
    (residue q x : Int) = x % (q : Int) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

def encodedFields (p : Layout) (ξ : Statement p.rows p.coefficients) :
    Fin (fieldCount p) → Nat :=
  Fin.addCases (expectedHeader p) (Fin.addCases
    (fun i => residue p.q (ξ.matrix (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))
    (fun i => residue p.q (ξ.target i)))

def encodeRaw (p : Layout) (ξ : Statement p.rows p.coefficients) : Raw p :=
  packFields p (encodedFields p ξ)

@[simp] theorem encodedFields_header (p : Layout)
    (ξ : Statement p.rows p.coefficients) (i : Fin 5) :
    encodedFields p ξ (headerField p i) = expectedHeader p i := by
  simp [encodedFields, headerField]
@[simp] theorem encodedFields_matrix (p : Layout)
    (ξ : Statement p.rows p.coefficients) (i : Fin p.rows) (j : Fin p.coefficients) :
    encodedFields p ξ (matrixField i j) = residue p.q (ξ.matrix i j) := by
  simp only [encodedFields, matrixField, Fin.addCases_right, Fin.addCases_left,
    Equiv.symm_apply_apply]
@[simp] theorem encodedFields_target (p : Layout)
    (ξ : Statement p.rows p.coefficients) (i : Fin p.rows) :
    encodedFields p ξ (targetField i) = residue p.q (ξ.target i) := by
  simp [encodedFields, targetField]

theorem encodedFields_lt (p : Layout) (hq : 0 < p.q)
    (ξ : Statement p.rows p.coefficients) (i : Fin (fieldCount p)) :
    encodedFields p ξ i < 2 ^ fieldWidth p := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change encodedFields p ξ (headerField p j) < _
    rw [encodedFields_header]
    exact expectedHeader_lt p j
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [encodedFields, Fin.addCases_right, Fin.addCases_left]
      have := residue_lt hq (ξ.matrix (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      have := public_bound p
      omega
    · simp only [encodedFields, Fin.addCases_right]
      have := residue_lt hq (ξ.target k)
      have := public_bound p
      omega

@[simp] theorem readField_encodeRaw (p : Layout) (hq : 0 < p.q)
    (ξ : Statement p.rows p.coefficients) (i : Fin (fieldCount p)) :
    readField (encodeRaw p ξ) i = encodedFields p ξ i := by
  simp [encodeRaw, Nat.mod_eq_of_lt (encodedFields_lt p hq ξ i)]

/-- A total candidate, including when headers are malformed. Its q and radius
always equal the public expected values, so the witness domain never changes. -/
def rawCandidate (p : Layout) (raw : Raw p) : Statement p.rows p.coefficients where
  q := p.q
  radius := p.radius
  matrix := fun i j => (readField raw (matrixField i j) : Int)
  target := fun i => (readField raw (targetField i) : Int)

def RawCanonical (p : Layout) (raw : Raw p) : Prop :=
  0 < p.q ∧ (∀ i, readField raw (headerField p i) = expectedHeader p i) ∧
    (∀ i j, readField raw (matrixField i j) < p.q) ∧
    (∀ i, readField raw (targetField i) < p.q)

instance (p : Layout) (raw : Raw p) : Decidable (RawCanonical p raw) := by
  unfold RawCanonical
  infer_instance

def rawValid (p : Layout) (raw : Raw p) : Bool := decide (RawCanonical p raw)

@[simp] theorem rawValid_iff (p : Layout) (raw : Raw p) :
    rawValid p raw = true ↔ RawCanonical p raw := by simp [rawValid]

/-- Normalization affects only public residues, never the integer witness. -/
def normalize (p : Layout) (ξ : Statement p.rows p.coefficients) :
    Statement p.rows p.coefficients where
  q := p.q
  radius := p.radius
  matrix := fun i j => (residue p.q (ξ.matrix i j) : Int)
  target := fun i => (residue p.q (ξ.target i) : Int)

@[simp] theorem rawCandidate_encodeRaw (p : Layout) (hq : 0 < p.q)
    (ξ : Statement p.rows p.coefficients) :
    rawCandidate p (encodeRaw p ξ) = normalize p ξ := by
  unfold rawCandidate normalize
  congr 1 <;> funext i
  · funext j
    simp [readField_encodeRaw p hq]
  · simp [readField_encodeRaw p hq]

@[simp] theorem rawValid_encodeRaw (p : Layout) (hq : 0 < p.q)
    (ξ : Statement p.rows p.coefficients) : rawValid p (encodeRaw p ξ) = true := by
  rw [rawValid_iff]
  refine ⟨hq, ?_, ?_, ?_⟩
  · intro i; simp [readField_encodeRaw p hq]
  · intro i j; simpa [readField_encodeRaw p hq] using residue_lt hq (ξ.matrix i j)
  · intro i; simpa [readField_encodeRaw p hq] using residue_lt hq (ξ.target i)

/-- Every accepted raw word has a unique canonical re-encoding. -/
theorem encodeRaw_rawCandidate (p : Layout) (raw : Raw p)
    (hraw : rawValid p raw = true) : encodeRaw p (rawCandidate p raw) = raw := by
  rw [rawValid_iff] at hraw
  apply Eq.trans (b := packFields p (readField raw)) _ (packFields_readField raw)
  apply congrArg (packFields p)
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change encodedFields p (rawCandidate p raw) (headerField p j) = _
    rw [encodedFields_header]
    exact (hraw.2.1 j).symm
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
      change encodedFields p (rawCandidate p raw) (matrixField i j) = _
      rw [encodedFields_matrix]
      change residue p.q (readField raw (matrixField i j)) = _
      unfold residue
      rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt (hraw.2.2.1 i j)]
      rfl
    · change encodedFields p (rawCandidate p raw) (targetField k) = _
      rw [encodedFields_target]
      change residue p.q (readField raw (targetField k)) = _
      unfold residue
      rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt (hraw.2.2.2 k)]
      rfl

end NuSeal.KEStatementEncoding
