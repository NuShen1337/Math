import Theoretical.Primitives.KEStatementEncoding
import Theoretical.Primitives.KEConstruction

set_option backward.isDefEq.respectTransparency false

/-! # Total κ-bit statement parsing and the raw KE relation -/
namespace NuSeal.KEStatementEncoding
open KEWitnessEncoding

/-- Out-of-capacity reads return zero; validity separately rejects short inputs. -/
def bitAt {kappa : Nat} (bits : StatementBits kappa) (i : Nat) : Bool :=
  if h : i < kappa then bits ⟨i, h⟩ else false

def rawPrefix (p : Layout) {kappa : Nat} (bits : StatementBits kappa) : Raw p :=
  fun i => bitAt bits i.val

def padRaw (p : Layout) (kappa : Nat) (raw : Raw p) : StatementBits kappa :=
  fun i => if h : i.val < rawLength p then raw ⟨i.val, h⟩ else false

/-- Total encoding, truncating only when the supplied public capacity is invalid. -/
def encode (p : Layout) (kappa : Nat) (ξ : Statement p.rows p.coefficients) :
    StatementBits kappa := padRaw p kappa (encodeRaw p ξ)

def candidate (p : Layout) {kappa : Nat} (bits : StatementBits kappa) :
    Statement p.rows p.coefficients := rawCandidate p (rawPrefix p bits)

def ZeroPadding (p : Layout) {kappa : Nat} (bits : StatementBits kappa) : Prop :=
  ∀ i : Fin kappa, rawLength p ≤ i.val → bits i = false

def Valid (p : Layout) {kappa : Nat} (bits : StatementBits kappa) : Prop :=
  rawLength p ≤ kappa ∧ RawCanonical p (rawPrefix p bits) ∧ ZeroPadding p bits

instance (p : Layout) {kappa : Nat} (bits : StatementBits kappa) : Decidable (Valid p bits) := by
  unfold Valid RawCanonical ZeroPadding
  infer_instance

def valid (p : Layout) {kappa : Nat} (bits : StatementBits kappa) : Bool :=
  decide (Valid p bits)

@[simp] theorem valid_iff (p : Layout) {kappa : Nat} (bits : StatementBits kappa) :
    valid p bits = true ↔ Valid p bits := by simp [valid]

@[simp] theorem rawPrefix_padRaw (p : Layout) {kappa : Nat} (hfit : rawLength p ≤ kappa)
    (raw : Raw p) : rawPrefix p (padRaw p kappa raw) = raw := by
  funext i
  have hi : i.val < kappa := lt_of_lt_of_le i.isLt hfit
  simp [rawPrefix, bitAt, padRaw, hi, i.isLt]

theorem zeroPadding_padRaw (p : Layout) (kappa : Nat) (raw : Raw p) :
    ZeroPadding p (padRaw p kappa raw) := by
  intro i hi
  simp [padRaw, Nat.not_lt.mpr hi]

theorem padRaw_rawPrefix (p : Layout) {kappa : Nat} (bits : StatementBits kappa)
    (hp : ZeroPadding p bits) : padRaw p kappa (rawPrefix p bits) = bits := by
  funext i
  by_cases hi : i.val < rawLength p
  · simp [padRaw, hi, rawPrefix, bitAt, i.isLt]
  · simp [padRaw, hi, hp i (Nat.le_of_not_lt hi)]

@[simp] theorem candidate_encode (p : Layout) {kappa : Nat} (hq : 0 < p.q)
    (hfit : rawLength p ≤ kappa) (ξ : Statement p.rows p.coefficients) :
    candidate p (encode p kappa ξ) = normalize p ξ := by
  simp [candidate, encode, rawPrefix_padRaw p hfit, rawCandidate_encodeRaw p hq]

@[simp] theorem valid_encode (p : Layout) {kappa : Nat} (hq : 0 < p.q)
    (hfit : rawLength p ≤ kappa) (ξ : Statement p.rows p.coefficients) :
    valid p (encode p kappa ξ) = true := by
  rw [valid_iff]
  refine ⟨hfit, ?_, zeroPadding_padRaw p kappa _⟩
  rw [encode, rawPrefix_padRaw p hfit]
  exact (rawValid_iff p _).mp (rawValid_encodeRaw p hq ξ)

/-- Canonicality includes every physical bit: re-encoding returns the whole κ word. -/
theorem encode_candidate (p : Layout) {kappa : Nat} (bits : StatementBits kappa)
    (hv : valid p bits = true) : encode p kappa (candidate p bits) = bits := by
  have h := (valid_iff p bits).mp hv
  unfold encode candidate
  rw [encodeRaw_rawCandidate p _ ((rawValid_iff p _).mpr h.2.1)]
  exact padRaw_rawPrefix p bits h.2.2

/-- Header errors, noncanonical residues, padding and capacity errors are all
checked before accepting the typed relation; the candidate itself stays total. -/
def rawR_KE (p : Layout) {kappa : Nat} (bits : StatementBits kappa)
    (ω : Witness p.coefficients p.radius) : Bool :=
  valid p bits && R_KE (candidate p bits) ω

theorem rawR_KE_iff (p : Layout) {kappa : Nat} (bits : StatementBits kappa)
    (ω : Witness p.coefficients p.radius) :
    rawR_KE p bits ω = true ↔ Valid p bits ∧ guard ω = true ∧ Canonical ω ∧
      ScalarRelation (candidate p bits) (KEWitnessEncoding.decode p.radius ω) := by
  simp only [rawR_KE, Bool.and_eq_true, valid_iff, R_KE_iff]
  rfl

theorem rawR_KE_sound (p : Layout) {kappa : Nat} (bits : StatementBits kappa)
    (ω : Witness p.coefficients p.radius) (hω : rawR_KE p bits ω = true) :
    ScalarRelation (candidate p bits) (KEWitnessEncoding.decode p.radius ω) :=
  ((rawR_KE_iff p bits ω).mp hω).2.2.2

theorem valid_reject_short (p : Layout) {kappa : Nat} (bits : StatementBits kappa)
    (hshort : kappa < rawLength p) : valid p bits = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact Nat.not_le_of_lt hshort ((valid_iff p bits).mp h).1

theorem valid_reject_zero_modulus (p : Layout) {kappa : Nat} (bits : StatementBits kappa)
    (hq : p.q = 0) : valid p bits = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have := ((valid_iff p bits).mp h).2.1.1
  omega

theorem valid_reject_header (p : Layout) {kappa : Nat} (bits : StatementBits kappa)
    (i : Fin 5) (hi : readField (rawPrefix p bits) (headerField p i) ≠ expectedHeader p i) :
    valid p bits = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact hi (((valid_iff p bits).mp h).2.1.2.1 i)

theorem valid_reject_matrix (p : Layout) {kappa : Nat} (bits : StatementBits kappa)
    (i : Fin p.rows) (j : Fin p.coefficients)
    (hi : p.q ≤ readField (rawPrefix p bits) (matrixField i j)) : valid p bits = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact Nat.not_lt_of_ge hi (((valid_iff p bits).mp h).2.1.2.2.1 i j)

theorem valid_reject_target (p : Layout) {kappa : Nat} (bits : StatementBits kappa)
    (i : Fin p.rows) (hi : p.q ≤ readField (rawPrefix p bits) (targetField i)) :
    valid p bits = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact Nat.not_lt_of_ge hi (((valid_iff p bits).mp h).2.1.2.2.2 i)

theorem valid_reject_padding (p : Layout) {kappa : Nat} (bits : StatementBits kappa)
    (i : Fin kappa) (hi : rawLength p ≤ i.val) (hb : bits i = true) :
    valid p bits = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hz := ((valid_iff p bits).mp h).2.2 i hi
  rw [hb] at hz
  contradiction

theorem rawR_KE_reject_invalid (p : Layout) {kappa : Nat} (bits : StatementBits kappa)
    (ω : Witness p.coefficients p.radius) (hv : valid p bits = false) :
    rawR_KE p bits ω = false := by simp [rawR_KE, hv]

theorem rawR_KE_reject_guard_zero (p : Layout) {kappa : Nat} (bits : StatementBits kappa)
    (ω : Witness p.coefficients p.radius) (hg : guard ω = false) :
    rawR_KE p bits ω = false := by
  simp [rawR_KE, R_KE_reject_guard_zero (candidate p bits) ω hg]

/-- Original §6.1 public capacity, including witness, inner repeated payload and
32 slack bits. This depends on public sizes only, never on parsed statement bits. -/
def kappa (p : Layout) (N repeatedPayload : Nat) : Nat :=
  nextPowerOfTwo (N + rawLength p + witnessLength p.coefficients p.radius + repeatedPayload + 32)

theorem rawLength_le_kappa (p : Layout) (N repeatedPayload : Nat) :
    rawLength p ≤ kappa p N repeatedPayload := by
  have := le_nextPowerOfTwo
    (N + rawLength p + witnessLength p.coefficients p.radius + repeatedPayload + 32)
  unfold kappa
  omega

/-- Actual one-graph KE semantics, with raw statement bits among known inputs. -/
def totalKEFunction (p : Layout) (kap : Nat)
    (input : Fin (witnessLength p.coefficients p.radius +
      KE.knownCount kap (witnessLength p.coefficients p.radius)) → Bool) : Option Bool :=
  KE.totalKEFunction (rawR_KE p) input

@[simp] theorem totalKEFunction_join (p : Layout) {kap : Nat}
    (bits : StatementBits kap) (ω : Witness p.coefficients p.radius)
    (message : Bool) (probe : Witness p.coefficients p.radius) :
    totalKEFunction p kap (KE.joinInput ω (KE.knownInput bits message probe)) =
      KE.evaluate (rawR_KE p bits) ω message probe := by
  exact KE.totalKEFunction_join _ _ _ _ _

end NuSeal.KEStatementEncoding
