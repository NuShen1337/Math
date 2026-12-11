import Theoretical.Transfer.OriginalReduction
import Theoretical.Transfer.MaskedSource
import MathlibImports
import Init.Data.BitVec.Lemmas

/-!
# Ordered sign-and-magnitude source encoding (§2.2)

Each coefficient occupies one sign bit followed by little-endian magnitude
bits. Coefficients are row-major: polynomial coordinate first, degree second.
Only the source verifier checks canonicality; the common raw parser and point
verifier retain their unrestricted fixed-length domain. These are executable
functions for supplied numerical parameters, not a NAND circuit size claim.
-/
namespace NuSeal.SourceEncoding
open RingEncoding
open scoped BigOperators

def magnitudeWidth (B : Nat) : Nat := Nat.clog 2 (B + 1)
def bitLength (r d B : Nat) : Nat := (r * d) * (magnitudeWidth B + 1)
def threshold (B F : Nat) : Int := (B : Int) ^ 2 / (1 + (F : Int) ^ 2)

theorem radius_lt_two_pow_width (B : Nat) : B < 2 ^ magnitudeWidth B := by
  have := Nat.le_pow_clog (by decide : 1 < 2) (B + 1)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self B) this

/-- The exact source-family length, with no additional padding bits. -/
theorem source_bitLength (N B : Nat) :
    bitLength (N ^ 2) 256 B = (256 * N ^ 2) * (Nat.clog 2 (B + 1) + 1) := by
  simp only [bitLength, magnitudeWidth, Nat.mul_comm (N ^ 2) 256]

def boolToBit (b : Bool) : ZMod 2 := if b then 1 else 0
def bitToBool (b : ZMod 2) : Bool := decide (b = 1)

@[simp] theorem bitToBool_boolToBit (b : Bool) : bitToBool (boolToBit b) = b := by
  cases b <;> decide
@[simp] theorem boolToBit_bitToBool (b : ZMod 2) : boolToBit (bitToBool b) = b := by
  change Fin 2 at b
  fin_cases b <;> rfl

/-- Explicit index: `(i*d + k)*(b+1) + j`. -/
def coefficientBitIndex {r d b : Nat} (i : Fin r) (k : Fin d) (j : Fin (b + 1)) :
    Fin ((r * d) * (b + 1)) := finProdFinEquiv (finProdFinEquiv (i, k), j)

theorem coefficientBitIndex_val {r d b : Nat} (i : Fin r) (k : Fin d)
    (j : Fin (b + 1)) :
    (coefficientBitIndex i k j).val = (i.val * d + k.val) * (b + 1) + j.val := by
  simp [coefficientBitIndex, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

def pack {r d b : Nat} (v : Fin r → Fin d → Fin (b + 1) → ZMod 2) :
    BinaryWord ((r * d) * (b + 1)) := fun n =>
  let ij := finProdFinEquiv.symm n
  let ik := finProdFinEquiv.symm ij.1
  v ik.1 ik.2 ij.2

@[simp] theorem pack_at {r d b : Nat} (v : Fin r → Fin d → Fin (b + 1) → ZMod 2)
    (i : Fin r) (k : Fin d) (j : Fin (b + 1)) :
    pack v (coefficientBitIndex i k j) = v i k j := by
  simp [pack, coefficientBitIndex]

def magnitude {b : Nat} (v : Fin (b + 1) → ZMod 2) : Nat :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin b => bitToBool (v j.succ)))).toNat

def sign {b : Nat} (v : Fin (b + 1) → ZMod 2) : Bool := bitToBool (v 0)
def decodeCoefficient {b : Nat} (v : Fin (b + 1) → ZMod 2) : Int :=
  if sign v then -(magnitude v : Int) else (magnitude v : Int)

def encodeCoefficient (b : Nat) (x : Int) : Fin (b + 1) → ZMod 2 :=
  Fin.cases (boolToBit (decide (x < 0)))
    (fun j => boolToBit ((BitVec.ofNat b x.natAbs).getLsbD j.val))

@[simp] theorem sign_encodeCoefficient (b : Nat) (x : Int) :
    sign (encodeCoefficient b x) = decide (x < 0) := by
  simp [sign, encodeCoefficient]

theorem magnitude_encodeCoefficient (b : Nat) (x : Int) :
    magnitude (encodeCoefficient b x) = x.natAbs % 2 ^ b := by
  unfold magnitude
  have h : BitVec.ofBoolListLE
      (List.ofFn (fun j : Fin b => bitToBool (encodeCoefficient b x j.succ))) =
      (BitVec.ofNat b x.natAbs).cast (List.length_ofFn.symm) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hj' : j < b := by simpa using hj
    rw [BitVec.getLsbD_ofBoolListLE]
    simp only [BitVec.getLsbD_cast]
    simp [encodeCoefficient, List.getD_eq_getElem?_getD, hj']
  rw [h]
  simp

@[simp] theorem decodeCoefficient_encode (b : Nat) (x : Int)
    (hx : x.natAbs < 2 ^ b) : decodeCoefficient (encodeCoefficient b x) = x := by
  rw [decodeCoefficient, sign_encodeCoefficient, magnitude_encodeCoefficient,
    Nat.mod_eq_of_lt hx]
  split_ifs with h
  · simp only [decide_eq_true_eq] at h
    rw [Int.natCast_natAbs, abs_of_neg h, neg_neg]
  · simp only [decide_eq_true_eq] at h
    exact Int.natAbs_of_nonneg (by omega)


theorem magnitude_lt {b : Nat} (v : Fin (b + 1) → ZMod 2) :
    magnitude v < 2 ^ b := by
  simpa only [magnitude, List.length_ofFn] using
    (BitVec.ofBoolListLE (List.ofFn (fun j : Fin b => bitToBool (v j.succ)))).isLt

theorem magnitude_bits {b : Nat} (v : Fin (b + 1) → ZMod 2) (j : Fin b) :
    (BitVec.ofNat b (magnitude v)).getLsbD j.val = bitToBool (v j.succ) := by
  rw [BitVec.getLsbD_ofNat]
  simp only [j.isLt, decide_true, Bool.true_and]
  change (BitVec.ofBoolListLE
    (List.ofFn (fun j : Fin b => bitToBool (v j.succ)))).getLsbD j.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD, j.isLt]

@[simp] theorem natAbs_decodeCoefficient {b : Nat} (v : Fin (b + 1) → ZMod 2) :
    (decodeCoefficient v).natAbs = magnitude v := by
  unfold decodeCoefficient
  split <;> simp

theorem encodeCoefficient_decode {b : Nat} (v : Fin (b + 1) → ZMod 2)
    (hzero : sign v = true → magnitude v ≠ 0) :
    encodeCoefficient b (decodeCoefficient v) = v := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · change boolToBit (decide (decodeCoefficient v < 0)) = v 0
    rw [← boolToBit_bitToBool (v 0)]
    apply congrArg boolToBit
    change decide (decodeCoefficient v < 0) = sign v
    cases hs : sign v with
    | false => simp [decodeCoefficient, hs]
    | true =>
      have hz := hzero hs
      simp [decodeCoefficient, hs, Nat.pos_of_ne_zero hz]
  · simp only [encodeCoefficient, Fin.cases_succ, natAbs_decodeCoefficient,
      magnitude_bits, boolToBit_bitToBool]

def coefficientBits {r d B : Nat} (u : BinaryWord (bitLength r d B))
    (i : Fin r) (k : Fin d) : Fin (magnitudeWidth B + 1) → ZMod 2 :=
  fun j => u (coefficientBitIndex i k j)

def decode {r d : Nat} (B : Nat) (u : BinaryWord (bitLength r d B)) :
    Fin r → Fin d → Int := fun i k => decodeCoefficient (coefficientBits u i k)

def encode {r d : Nat} (B : Nat) (y : Fin r → Fin d → Int) :
    BinaryWord (bitLength r d B) := pack (fun i k => encodeCoefficient (magnitudeWidth B) (y i k))

@[simp] theorem coefficientBits_encode {r d : Nat} (B : Nat)
    (y : Fin r → Fin d → Int) (i : Fin r) (k : Fin d) :
    coefficientBits (encode B y) i k = encodeCoefficient (magnitudeWidth B) (y i k) := by
  funext j
  simp only [coefficientBits, encode, pack_at]

theorem decode_encode {r d : Nat} (B : Nat) (y : Fin r → Fin d → Int)
    (hy : ∀ i k, (y i k).natAbs ≤ B) : decode B (encode B y) = y := by
  funext i k
  simp only [decode, coefficientBits_encode]
  exact decodeCoefficient_encode _ _ (lt_of_le_of_lt (hy i k) (radius_lt_two_pow_width B))

/-- Exactly the two invalid sign/magnitude cases are rejected. There are no
unused coefficient slots or padding bits in this layout. -/
def Canonical {r d : Nat} (B : Nat) (u : BinaryWord (bitLength r d B)) : Prop :=
  ∀ i k, magnitude (coefficientBits u i k) ≤ B ∧
    (sign (coefficientBits u i k) = true → magnitude (coefficientBits u i k) ≠ 0)

instance {r d B : Nat} (u : BinaryWord (bitLength r d B)) : Decidable (Canonical B u) := by
  unfold Canonical
  infer_instance

theorem encode_canonical {r d : Nat} (B : Nat) (y : Fin r → Fin d → Int)
    (hy : ∀ i k, (y i k).natAbs ≤ B) : Canonical B (encode B y) := by
  intro i k
  rw [coefficientBits_encode, magnitude_encodeCoefficient,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (hy i k) (radius_lt_two_pow_width B)),
    sign_encodeCoefficient]
  refine ⟨hy i k, ?_⟩
  simp only [decide_eq_true_eq, ne_eq, Int.natAbs_eq_zero]
  intro h
  omega



theorem encode_decode {r d : Nat} (B : Nat) (u : BinaryWord (bitLength r d B))
    (hu : Canonical B u) : encode B (decode B u) = u := by
  funext n
  let ij := finProdFinEquiv.symm n
  let ik := finProdFinEquiv.symm ij.1
  have hn : coefficientBitIndex ik.1 ik.2 ij.2 = n := by
    change finProdFinEquiv (finProdFinEquiv
      (finProdFinEquiv.symm ij.1), ij.2) = n
    rw [Equiv.apply_symm_apply]
    exact Equiv.apply_symm_apply _ n
  rw [← hn]
  change encode B (decode B u) (coefficientBitIndex ik.1 ik.2 ij.2) = _
  rw [encode, pack_at]
  change encodeCoefficient (magnitudeWidth B)
    (decodeCoefficient (coefficientBits u ik.1 ik.2)) ij.2 = _
  rw [encodeCoefficient_decode _ (hu ik.1 ik.2).2]
  rfl

/-- The sum visits all `r*d` original integer coefficients. -/
def magnitudeNormSq {r d B : Nat} (u : BinaryWord (bitLength r d B)) : Int :=
  ∑ i, ∑ k, (magnitude (coefficientBits u i k) : Int) ^ 2

theorem decoded_norm {r d : Nat} (B : Nat) (u : BinaryWord (bitLength r d B)) :
    vectorNormSq (decode B u) = magnitudeNormSq u := by
  unfold vectorNormSq coeffNormSq magnitudeNormSq decode
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  unfold decodeCoefficient
  split <;> simp

theorem norm_le_threshold_iff (B F : Nat) (norm : Int) :
    norm ≤ threshold B F ↔ (1 + (F : Int) ^ 2) * norm ≤ (B : Int) ^ 2 := by
  rw [threshold, Int.le_ediv_iff_mul_le (by positivity)]
  rw [mul_comm]

/-- Executable C_a: sign/magnitude canonicality, the exact integer rows in
all degrees, and the floor-divided squared-norm threshold. -/
def sourceVerifier {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (u : BinaryWord (bitLength r d B)) : Bool :=
  decide (Canonical B u ∧
    (∀ j k, rowEval S (fun i => decode B u i k) j = oneCoeffs d k) ∧
    magnitudeNormSq u ≤ threshold B F)

theorem sourceVerifier_iff {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (u : BinaryWord (bitLength r d B)) :
    sourceVerifier B F S u = true ↔
      Canonical B u ∧ CoefficientCoreRelation B F S (decode B u) := by
  simp only [sourceVerifier, decide_eq_true_eq, CoefficientCoreRelation,
    ← decoded_norm B u, norm_le_threshold_iff]

theorem sourceVerifier_sound {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (u : BinaryWord (bitLength r d B)) (hu : sourceVerifier B F S u = true) :
    CoefficientCoreRelation B F S (decode B u) := (sourceVerifier_iff B F S u).mp hu |>.2

theorem core_coordinate_bound {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (y : Fin r → Fin d → Int) (hy : CoefficientCoreRelation B F S y) :
    ∀ i k, (y i k).natAbs ≤ B := by
  have hn : vectorNormSq y ≤ (B : Int) ^ 2 := by
    have hpos := vectorNormSq_nonneg y
    have hsq : 0 ≤ (F : Int) ^ 2 := sq_nonneg _
    nlinarith [hy.2, mul_nonneg hsq hpos]
  intro i k
  have hc := vector_coordinate_abs_le y B (Int.natCast_nonneg B) hn i k
  rw [← Int.natCast_natAbs] at hc
  exact_mod_cast hc

theorem sourceVerifier_complete {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (y : Fin r → Fin d → Int) (hy : CoefficientCoreRelation B F S y) :
    sourceVerifier B F S (encode B y) = true := by
  have hb := core_coordinate_bound B F S y hy
  apply (sourceVerifier_iff B F S _).mpr
  exact ⟨encode_canonical B y hb, by simpa only [decode_encode B y hb] using hy⟩


/-- Every accepted bit string is exactly the canonical re-encoding of its
integer witness; no alternate negative-zero or redundant-bit representation
can survive this verifier. -/
theorem accepted_reencode {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (u : BinaryWord (bitLength r d B)) (hu : sourceVerifier B F S u = true) :
    encode B (decode B u) = u := encode_decode B u ((sourceVerifier_iff B F S u).mp hu).1

theorem sourceVerifier_reject_negative_zero {r d t : Nat} (B F : Nat)
    (S : Fin t → Fin r → Int) (u : BinaryWord (bitLength r d B))
    (i : Fin r) (k : Fin d) (hs : sign (coefficientBits u i k) = true)
    (hz : magnitude (coefficientBits u i k) = 0) : sourceVerifier B F S u = false := by
  apply Bool.eq_false_iff.mpr
  intro hu
  exact ((sourceVerifier_iff B F S u).mp hu).1 i k |>.2 hs hz

theorem sourceVerifier_reject_large_magnitude {r d t : Nat} (B F : Nat)
    (S : Fin t → Fin r → Int) (u : BinaryWord (bitLength r d B))
    (i : Fin r) (k : Fin d) (hB : B < magnitude (coefficientBits u i k)) :
    sourceVerifier B F S u = false := by
  apply Bool.eq_false_iff.mpr
  intro hu
  exact Nat.not_le_of_lt hB (((sourceVerifier_iff B F S u).mp hu).1 i k).1

theorem sourceVerifier_exists_iff {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int) :
    (∃ u : BinaryWord (bitLength r d B), sourceVerifier B F S u = true) ↔
      ∃ y : Fin r → Fin d → Int, CoefficientCoreRelation B F S y := by
  exact ⟨fun ⟨u, hu⟩ => ⟨decode B u, sourceVerifier_sound B F S u hu⟩,
    fun ⟨y, hy⟩ => ⟨encode B y, sourceVerifier_complete B F S y hy⟩⟩

/-- The actual original-radius final check, with explicit sign/magnitude
decoding and no caller-supplied decoder correctness assumption. -/
theorem sourceVerifier_finalSourceCheck {r d t z : Nat} (p : SourceParameters)
    (S : Fin t → Fin r → Int) (u : BinaryWord (bitLength r d p.radius))
    (hu : sourceVerifier p.radius p.scale S u = true) :
    finalSourceCheck (z := z) p S (decode p.radius u) = true :=
  finalSourceCheck_complete p S _ (sourceVerifier_sound _ _ _ _ hu)

/-- The exact generated q, multiplicative order, radius and scale close the
reverse implication by the already proved all-coefficient nonwrap theorem. -/
theorem generated_sourceVerifier_iff_finalSourceCheck (N : Nat) (hN : 16 ≤ N)
    {t z : Nat} (S : Fin t → Fin (N ^ 2) → Int) (hS : BinaryMatrix S)
    (u : BinaryWord (bitLength (N ^ 2) 256 (generatedSourceParameters N hN).radius)) :
    let p := generatedSourceParameters N hN
    sourceVerifier p.radius p.scale S u = true ↔
      Canonical p.radius u ∧ finalSourceCheck (z := z) p S (decode p.radius u) = true := by
  dsimp only
  rw [sourceVerifier_iff]
  refine and_congr_right fun _ => ⟨fun hy => finalSourceCheck_complete _ _ _ hy, ?_⟩
  intro hc
  exact generated_finalSourceCheck_sound N hN S _ (by omega) hS hc

/-- Inverse XOR changes only the bits presented to the proved decoder. This
works on every slice, without requiring isolation or a norm-isometry claim. -/
theorem masked_sourceVerifier_finalSourceCheck {r d t z : Nat} (p : SourceParameters)
    (S : Fin t → Fin r → Int) (h : IsolationOutcome (bitLength r d p.radius))
    (eta u : BinaryWord (bitLength r d p.radius))
    (hu : maskedSourceVerifier (sourceVerifier p.radius p.scale S) h eta u = true) :
    finalSourceCheck (z := z) p S (decode p.radius (u + eta)) = true :=
  sourceVerifier_finalSourceCheck p S _
    (maskedSourceVerifier_sound _ h eta u hu)

/-- The raw source program uses the shared exact-length parser. -/
def rawSourceVerifier {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (raw : List (ZMod 2)) : Bool :=
  parseWordAndRun (parseBinaryWord (bitLength r d B)) (sourceVerifier B F S) raw

theorem rawSourceVerifier_reject_length {r d t : Nat} (B F : Nat)
    (S : Fin t → Fin r → Int) (raw : List (ZMod 2))
    (hlen : raw.length ≠ bitLength r d B) : rawSourceVerifier (d := d) B F S raw = false := by
  unfold rawSourceVerifier parseWordAndRun
  rw [(parseBinaryWord_eq_none_iff _ _).mpr hlen]

theorem rawSourceVerifier_complete {r d t : Nat} (B F : Nat)
    (S : Fin t → Fin r → Int) (y : Fin r → Fin d → Int)
    (hy : CoefficientCoreRelation B F S y) :
    rawSourceVerifier (d := d) B F S (List.ofFn (encode B y)) = true := by
  simp only [rawSourceVerifier, parseWordAndRun, parseBinaryWord_ofFn]
  exact sourceVerifier_complete B F S y hy

/-- Point checking continues to accept every one of its raw points, even
when C_a rejects that point. No canonicality predicate guards this branch. -/
theorem raw_point_accepts_source_rejected {r d t : Nat} (B F : Nat)
    (S : Fin t → Fin r → Int) (u : BinaryWord (bitLength r d B))
    (hu : sourceVerifier B F S u = false) :
    rawSourceVerifier (d := d) B F S (List.ofFn u) = false ∧
      parseWordAndRun (parseBinaryWord (bitLength r d B)) (pointVerifier u) (List.ofFn u) = true := by
  constructor
  · simpa only [rawSourceVerifier, parseWordAndRun, parseBinaryWord_ofFn] using hu
  · exact raw_pointVerifier_self u

/-- Instantiating the source/point functionality bridge now uses the proved
canonical source verifier on its exact entire bit domain. -/
theorem isolated_encoded_source_eq_raw_point {r d t : Nat} (B F : Nat)
    (S : Fin t → Fin r → Int) (h : IsolationOutcome (bitLength r d B))
    (hisolated : isolationCount (verifierSolutions (sourceVerifier B F S)) h = 1) :
    ∃ w, sourceVerifier B F S w = true ∧ ∀ eta,
      parseWordAndRun (parseBinaryWord (bitLength r d B))
        (maskedSourceVerifier (sourceVerifier B F S) h eta) =
      parseWordAndRun (parseBinaryWord (bitLength r d B)) (pointVerifier (w + eta)) :=
  isolated_raw_binary_source_eq_point (sourceVerifier B F S) h hisolated


theorem threshold_bounds (B F : Nat) :
    0 ≤ threshold B F ∧ threshold B F < (2 : Int) ^ (2 * magnitudeWidth B) := by
  have hnonneg : 0 ≤ threshold B F := Int.ediv_nonneg (sq_nonneg _) (by positivity)
  have hle : threshold B F ≤ (B : Int) ^ 2 := Int.ediv_le_self _ (sq_nonneg _)
  have hB : (B : Int) < (2 : Int) ^ magnitudeWidth B := by
    exact_mod_cast radius_lt_two_pow_width B
  have hpow : 0 < (2 : Int) ^ magnitudeWidth B := by positivity
  have hsq : (B : Int) ^ 2 < ((2 : Int) ^ magnitudeWidth B) ^ 2 := by
    nlinarith [Int.natCast_nonneg B]
  rw [← pow_mul, Nat.mul_comm] at hsq
  exact ⟨hnonneg, lt_of_le_of_lt hle hsq⟩

theorem two_pow_width_le_twice_radius (B : Nat) (hB : 0 < B) :
    2 ^ magnitudeWidth B ≤ 2 * B := by
  have hb : 0 < magnitudeWidth B := Nat.clog_pos (by decide) (by omega)
  have hpred := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < B + 1 by omega)
  change 2 ^ (magnitudeWidth B).pred < B + 1 at hpred
  calc
    2 ^ magnitudeWidth B = 2 ^ ((magnitudeWidth B).pred + 1) := by
      exact congrArg (fun e => 2 ^ e) (Nat.succ_pred_eq_of_pos hb).symm
    _ = 2 ^ (magnitudeWidth B).pred * 2 := pow_succ _ _
    _ ≤ B * 2 := Nat.mul_le_mul_right 2 (by omega)
    _ = 2 * B := Nat.mul_comm _ _

theorem generated_two_pow_width_bound (N : Nat) (hN : 16 ≤ N) :
    let p := generatedSourceParameters N hN
    2 ^ magnitudeWidth p.radius ≤ 2 ^ 11 * N ^ 2 := by
  dsimp only
  let p := generatedSourceParameters N hN
  have hpar := generatedSourceParameters_conditions N hN
  have hrad := source_radius_le_twice_dimension p hN hpar.1 hpar.2.1
    (lt_of_le_of_lt (Nat.zero_le _) hpar.2.2.1) hpar.2.2.2
  have hwidth := generated_source_width_gt_twice_k N hN
  have hrpos : 0 < p.radius := by
    apply ceilSqrt_pos
    change 0 < 1024 * (256 * p.width)
    have hw : 0 < p.width := lt_of_le_of_lt (Nat.zero_le _) hwidth
    positivity
  have h := two_pow_width_le_twice_radius p.radius hrpos
  change p.radius ≤ 2 * (512 * N ^ 2) at hrad
  change 2 ^ magnitudeWidth p.radius ≤ 2 ^ 11 * N ^ 2
  norm_num
  omega

/-- An integer-log presentation valid even when N is not a power of two.
Together with the preceding exact power bound this supplies the source
magnitude storage budget, independently of any later circuit compilation. -/
theorem generated_magnitudeWidth_bound (N : Nat) (hN : 16 ≤ N) :
    let p := generatedSourceParameters N hN
    magnitudeWidth p.radius ≤ 11 + 2 * Nat.clog 2 N := by
  dsimp only
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  have h := generated_two_pow_width_bound N hN
  have hNpow := Nat.le_pow_clog (by decide : 1 < 2) N
  calc
    2 ^ magnitudeWidth (generatedSourceParameters N hN).radius ≤ 2 ^ 11 * N ^ 2 := h
    _ ≤ 2 ^ 11 * (2 ^ Nat.clog 2 N) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hNpow 2)
    _ = 2 ^ (11 + 2 * Nat.clog 2 N) := by rw [← pow_mul, ← pow_add]; congr 2; omega

end NuSeal.SourceEncoding
