import Theoretical.Circuits.KERelationCircuitInputs

set_option backward.isDefEq.respectTransparency false

/-! # NAND validation of raw KE inputs and exact witness norms -/
set_option maxHeartbeats 4000000

namespace NuSeal.KERelationCircuit
open NandArithmetic KEStatementEncoding
open scoped BigOperators

def headerCircuit (p : Layout) (κ : Nat) : Circuit (inputs p κ) 1 :=
  Circuit.all (one p κ) (fun i : Fin 5 =>
    Circuit.checkEQ (one p κ) (fieldCircuit p κ (headerField p i))
      (Circuit.constWord (one p κ) (fieldWidth p) (expectedHeader p i)))

theorem headerCircuit_eval (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    (headerCircuit p κ).eval (rawInputs p bits ω) 0 = true ↔
      ∀ i, readField (rawPrefix p bits) (headerField p i) = expectedHeader p i := by
  rw [headerCircuit, Circuit.eval_all _ _ _ (rawInputs_one p bits ω)]
  apply forall_congr'; intro i
  rw [Circuit.eval_checkEQ _ _ _ _ (rawInputs_one p bits ω), fieldCircuit_value,
    Circuit.constWord_value _ _ _ _ (rawInputs_one p bits ω) (expectedHeader_lt p i)]

def residueCircuit (p : Layout) (κ : Nat) (i : Fin (fieldCount p)) :
    Circuit (inputs p κ) 1 :=
  Circuit.checkLE (one p κ) (fieldCircuit p κ i)
    (Circuit.constWord (one p κ) (fieldWidth p) (p.q - 1))

theorem residueCircuit_eval (p : Layout) {κ : Nat} (hq : 0 < p.q)
    (bits : StatementBits κ) (ω : KEWitnessEncoding.Witness p.coefficients p.radius)
    (i : Fin (fieldCount p)) :
    (residueCircuit p κ i).eval (rawInputs p bits ω) 0 = true ↔
      readField (rawPrefix p bits) i < p.q := by
  have hb : p.q - 1 < 2 ^ fieldWidth p := by have := public_bound p; omega
  rw [residueCircuit, Circuit.eval_checkLE _ _ _ _ (rawInputs_one p bits ω),
    fieldCircuit_value, Circuit.constWord_value _ _ _ _ (rawInputs_one p bits ω) hb]
  omega

def matrixCanonicalCircuit (p : Layout) (κ : Nat) : Circuit (inputs p κ) 1 :=
  Circuit.all (one p κ) (fun i : Fin p.rows =>
    Circuit.all (one p κ) (fun j : Fin p.coefficients =>
      residueCircuit p κ (matrixField i j)))
def targetCanonicalCircuit (p : Layout) (κ : Nat) : Circuit (inputs p κ) 1 :=
  Circuit.all (one p κ) (fun i : Fin p.rows => residueCircuit p κ (targetField i))

theorem matrixCanonicalCircuit_eval (p : Layout) {κ : Nat} (hq : 0 < p.q)
    (bits : StatementBits κ) (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    (matrixCanonicalCircuit p κ).eval (rawInputs p bits ω) 0 = true ↔
      ∀ i j, readField (rawPrefix p bits) (matrixField i j) < p.q := by
  simp only [matrixCanonicalCircuit, Circuit.eval_all _ _ _ (rawInputs_one p bits ω),
    residueCircuit_eval p hq]

theorem targetCanonicalCircuit_eval (p : Layout) {κ : Nat} (hq : 0 < p.q)
    (bits : StatementBits κ) (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    (targetCanonicalCircuit p κ).eval (rawInputs p bits ω) 0 = true ↔
      ∀ i, readField (rawPrefix p bits) (targetField i) < p.q := by
  simp only [targetCanonicalCircuit, Circuit.eval_all _ _ _ (rawInputs_one p bits ω),
    residueCircuit_eval p hq]

def paddingBitCircuit (p : Layout) (κ : Nat) (i : Fin κ) : Circuit (inputs p κ) 1 :=
  if rawLength p ≤ i.val then Circuit.not.relabel (fun _ => statementIndex p i)
  else Circuit.select (fun _ => one p κ)
def paddingCircuit (p : Layout) (κ : Nat) : Circuit (inputs p κ) 1 :=
  Circuit.all (one p κ) (paddingBitCircuit p κ)

theorem paddingBitCircuit_eval (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) (i : Fin κ) :
    (paddingBitCircuit p κ i).eval (rawInputs p bits ω) 0 = true ↔
      (rawLength p ≤ i.val → bits i = false) := by
  by_cases hi : rawLength p ≤ i.val <;>
    simp [paddingBitCircuit, hi, Function.comp_def]

theorem paddingCircuit_eval (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    (paddingCircuit p κ).eval (rawInputs p bits ω) 0 = true ↔ ZeroPadding p bits := by
  simp only [paddingCircuit, Circuit.eval_all _ _ _ (rawInputs_one p bits ω),
    paddingBitCircuit_eval, ZeroPadding]

/-- Capacity and modulus are public branch choices; every raw bit is checked. -/
def validCircuit (p : Layout) (κ : Nat) : Circuit (inputs p κ) 1 :=
  if rawLength p ≤ κ ∧ 0 < p.q then
    ((headerCircuit p κ).fanout
      (((matrixCanonicalCircuit p κ).fanout
        (((targetCanonicalCircuit p κ).fanout (paddingCircuit p κ)).comp Circuit.and)
      ).comp Circuit.and)).comp Circuit.and
  else Circuit.select (fun _ => zero p κ)

theorem validCircuit_eval_iff (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    (validCircuit p κ).eval (rawInputs p bits ω) 0 = true ↔ Valid p bits := by
  by_cases h : rawLength p ≤ κ ∧ 0 < p.q
  · rw [validCircuit, ite_eq_left h]
    simp only [Circuit.eval_andPair, Bool.and_eq_true,
      headerCircuit_eval, matrixCanonicalCircuit_eval p h.2,
      targetCanonicalCircuit_eval p h.2, paddingCircuit_eval]
    simp only [Valid, RawCanonical, h.1, h.2, true_and]
    tauto
  · have hn : ¬ Valid p bits := fun hv => h ⟨hv.1, hv.2.1.1⟩
    simp [validCircuit, h, hn]

theorem validCircuit_eval (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    (validCircuit p κ).eval (rawInputs p bits ω) 0 = valid p bits := by
  apply Bool.eq_iff_iff.mpr
  rw [validCircuit_eval_iff, valid_iff]

def guardCircuit (p : Layout) (κ : Nat) : Circuit (inputs p κ) 1 :=
  Circuit.select (fun _ => witnessIndex p κ
    (Fin.last (KEWitnessEncoding.payloadLength p.coefficients p.radius)))

def canonicalCircuit (p : Layout) (κ : Nat) : Circuit (inputs p κ) 1 :=
  (SourceCircuit.canonicalCircuit (r := p.coefficients) (d := 1) p.radius).relabel
    (sourceInputMap p κ)

@[simp] theorem guardCircuit_eval (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    (guardCircuit p κ).eval (rawInputs p bits ω) 0 = KEWitnessEncoding.guard ω := by
  simp [guardCircuit, KEWitnessEncoding.guard]

theorem canonicalCircuit_eval (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    (canonicalCircuit p κ).eval (rawInputs p bits ω) 0 = true ↔ KEWitnessEncoding.Canonical ω := by
  rw [canonicalCircuit, Circuit.eval_relabel, sourceInputMap_eval, SourceCircuit.canonicalCircuit_eval]
  change _ ↔ SourceEncoding.Canonical p.radius
    (SourceCircuitSemantics.toBinaryWord (payloadBits ω))
  simp only [SourceEncoding.Canonical, SourceCircuitSemantics.source_magnitude,
    SourceCircuitSemantics.source_sign]

def normSumCircuit (p : Layout) (κ : Nat) :
    Circuit (inputs p κ) (SourceCircuit.workWidth p.coefficients 1 p.radius) :=
  (SourceCircuit.normSumCircuit (r := p.coefficients) (d := 1) p.radius).relabel
    (sourceInputMap p κ)

theorem normSumCircuit_value (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    wordValue ((normSumCircuit p κ).eval (rawInputs p bits ω)) =
      SourceCircuitSemantics.normSqNat (payloadBits ω) := by
  rw [normSumCircuit, Circuit.eval_relabel, sourceInputMap_eval, SourceCircuit.normSumCircuit_value]

theorem normSqNat_cast (p : Layout) (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    (SourceCircuitSemantics.normSqNat (payloadBits ω) : Int) =
      KEWitnessEncoding.normSq (KEWitnessEncoding.decode p.radius ω) := by
  rw [KEWitnessEncoding.decoded_norm]
  simp only [SourceCircuitSemantics.normSqNat, Nat.cast_sum, Nat.cast_pow]
  simp only [Fin.sum_univ_one]
  unfold KEWitnessEncoding.magnitudeNormSq KEWitnessEncoding.coefficientBits
  rw [← payloadBits_binary]
  simp only [SourceCircuitSemantics.source_magnitude]

def normCircuit (p : Layout) (κ : Nat) : Circuit (inputs p κ) 1 :=
  Circuit.checkLE (one p κ) (normSumCircuit p κ)
    (Circuit.constWord (one p κ) (SourceCircuit.workWidth p.coefficients 1 p.radius)
      (p.radius ^ 2))

theorem normCircuit_eval (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    (normCircuit p κ).eval (rawInputs p bits ω) 0 = true ↔
      KEWitnessEncoding.normSq (KEWitnessEncoding.decode p.radius ω) ≤ (p.radius : Int) ^ 2 := by
  have hb : p.radius ^ 2 < 2 ^ SourceCircuit.workWidth p.coefficients 1 p.radius :=
    lt_of_lt_of_le
      (SourceCircuitSemantics.sq_lt_two_pow_twice (SourceEncoding.radius_lt_two_pow_width p.radius))
      (Nat.pow_le_pow_right (by decide) (by unfold SourceCircuit.workWidth; omega))
  rw [normCircuit, Circuit.eval_checkLE _ _ _ _ (rawInputs_one p bits ω),
    normSumCircuit_value, Circuit.constWord_value _ _ _ _ (rawInputs_one p bits ω) hb,
    ← normSqNat_cast]
  exact_mod_cast (Iff.rfl : SourceCircuitSemantics.normSqNat (payloadBits ω) ≤ p.radius ^ 2 ↔ _)

@[simp] theorem headerCircuit_gates (p : Layout) (κ : Nat) :
    (headerCircuit p κ).gates = 5 * (40 * fieldWidth p + 6) := by
  simp [headerCircuit]
  ring

@[simp] theorem residueCircuit_gates (p : Layout) (κ : Nat)
    (i : Fin (fieldCount p)) :
    (residueCircuit p κ i).gates = 20 * fieldWidth p + 1 := by
  simp [residueCircuit, Nat.add_comm]

@[simp] theorem matrixCanonicalCircuit_gates (p : Layout) (κ : Nat) :
    (matrixCanonicalCircuit p κ).gates =
      p.rows * (p.coefficients * (20 * fieldWidth p + 3) + 2) := by
  simp [matrixCanonicalCircuit]
  ring

@[simp] theorem targetCanonicalCircuit_gates (p : Layout) (κ : Nat) :
    (targetCanonicalCircuit p κ).gates = p.rows * (20 * fieldWidth p + 3) := by
  simp [targetCanonicalCircuit]
  ring

theorem paddingBitCircuit_gates_le (p : Layout) (κ : Nat) (i : Fin κ) :
    (paddingBitCircuit p κ i).gates ≤ 1 := by
  unfold paddingBitCircuit
  split <;> simp

theorem paddingCircuit_gates_le (p : Layout) (κ : Nat) :
    (paddingCircuit p κ).gates ≤ 3 * κ := by
  rw [paddingCircuit, Circuit.gates_all]
  have hs : (∑ i : Fin κ, (paddingBitCircuit p κ i).gates) ≤ κ := by
    calc
      _ ≤ ∑ _i : Fin κ, 1 := Finset.sum_le_sum (fun i _ => paddingBitCircuit_gates_le p κ i)
      _ = _ := by simp
  omega

/-- Polynomial in the public field width, dimensions and supplied capacity. -/
def validCost (p : Layout) (κ : Nat) : Nat :=
  5 * (40 * fieldWidth p + 6) +
    p.rows * (p.coefficients * (20 * fieldWidth p + 3) + 2) +
    p.rows * (20 * fieldWidth p + 3) + 3 * κ + 6

theorem validCircuit_gates_le (p : Layout) (κ : Nat) :
    (validCircuit p κ).gates ≤ validCost p κ := by
  unfold validCircuit
  split
  · simp only [Circuit.gates_comp, Circuit.gates_fanout, Circuit.gates_and,
      headerCircuit_gates, matrixCanonicalCircuit_gates, targetCanonicalCircuit_gates]
    have := paddingCircuit_gates_le p κ
    unfold validCost
    omega
  · simp

@[simp] theorem guardCircuit_gates (p : Layout) (κ : Nat) :
    (guardCircuit p κ).gates = 0 := rfl

@[simp] theorem canonicalCircuit_gates (p : Layout) (κ : Nat) :
    (canonicalCircuit p κ).gates =
      p.coefficients * (40 * SourceEncoding.magnitudeWidth p.radius + 7) := by
  simp [canonicalCircuit]

theorem normSumCircuit_gates_le (p : Layout) (κ : Nat) :
    (normSumCircuit p κ).gates ≤
      p.coefficients * (SourceCircuit.squareCost p.radius + 1 +
        19 * SourceCircuit.workWidth p.coefficients 1 p.radius) + 1 := by
  simp only [normSumCircuit, Circuit.gates_relabel, SourceCircuit.normSumCircuit]
  have h := Circuit.gates_sumWords_le (SourceCircuit.one p.coefficients 1 p.radius)
    (SourceCircuit.normSummands (r := p.coefficients) (d := 1) p.radius)
    (SourceCircuit.squareCost p.radius) (fun _ => SourceCircuit.squareCircuit_gates_le p.radius _ _)
  simpa only [Nat.mul_one] using h

theorem normCircuit_gates_le (p : Layout) (κ : Nat) :
    (normCircuit p κ).gates ≤ SourceCircuit.normCost p.coefficients 1 p.radius := by
  simp only [normCircuit, Circuit.gates_checkLE, Circuit.gates_constWord]
  have := normSumCircuit_gates_le p κ
  unfold SourceCircuit.normCost
  simp only [Nat.mul_one]
  omega

/-- Guard, canonical signed encoding, and exact unreduced norm. -/
def witnessChecksCircuit (p : Layout) (κ : Nat) : Circuit (inputs p κ) 1 :=
  ((guardCircuit p κ).fanout
    (((canonicalCircuit p κ).fanout (normCircuit p κ)).comp Circuit.and)).comp Circuit.and

theorem witnessChecksCircuit_eval (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    (witnessChecksCircuit p κ).eval (rawInputs p bits ω) 0 = true ↔
      KEWitnessEncoding.guard ω = true ∧ KEWitnessEncoding.Canonical ω ∧
        KEWitnessEncoding.normSq (KEWitnessEncoding.decode p.radius ω) ≤ (p.radius : Int) ^ 2 := by
  simp only [witnessChecksCircuit, Circuit.eval_andPair, Bool.and_eq_true,
    guardCircuit_eval, canonicalCircuit_eval, normCircuit_eval]

def witnessChecksCost (p : Layout) : Nat :=
  p.coefficients * (40 * SourceEncoding.magnitudeWidth p.radius + 7) +
    SourceCircuit.normCost p.coefficients 1 p.radius + 4

theorem witnessChecksCircuit_gates_le (p : Layout) (κ : Nat) :
    (witnessChecksCircuit p κ).gates ≤ witnessChecksCost p := by
  simp only [witnessChecksCircuit, Circuit.gates_comp, Circuit.gates_fanout,
    Circuit.gates_and, guardCircuit_gates, canonicalCircuit_gates]
  have := normCircuit_gates_le p κ
  unfold witnessChecksCost
  omega

theorem witnessChecksCost_polynomial (p : Layout) :
    witnessChecksCost p =
      p.coefficients * (40 * SourceEncoding.magnitudeWidth p.radius + 7) +
      p.coefficients * (21 * SourceEncoding.magnitudeWidth p.radius *
        (2 * SourceEncoding.magnitudeWidth p.radius + 1) + 3 +
        19 * (2 * SourceEncoding.magnitudeWidth p.radius + 2 * p.coefficients + 2)) +
      20 * (2 * SourceEncoding.magnitudeWidth p.radius + 2 * p.coefficients + 2) + 6 := by
  unfold witnessChecksCost SourceCircuit.normCost SourceCircuit.squareCost SourceCircuit.workWidth
  ring

end NuSeal.KERelationCircuit
