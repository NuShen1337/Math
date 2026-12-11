import Theoretical.Circuits.KERelationCircuitInputs
import Theoretical.Circuits.KERelationCircuitMod
import Theoretical.Circuits.KERelationCircuitSemantics

/-! # Every variable-statement matrix row as a fixed polynomial NAND DAG -/
set_option maxHeartbeats 4000000
namespace NuSeal.KERelationCircuit
open NandArithmetic KEStatementEncoding SourceCircuitSemantics
open scoped BigOperators

def rowWidth (p : Layout) : Nat := fieldWidth p + SourceEncoding.magnitudeWidth p.radius + p.coefficients + 2

def witnessMagnitude {p : Layout} (ω : KEWitnessEncoding.Witness p.coefficients p.radius)
    (j : Fin p.coefficients) : Nat := coefficientMagnitude (payloadBits ω) j 0
def witnessSign {p : Layout} (ω : KEWitnessEncoding.Witness p.coefficients p.radius)
    (j : Fin p.coefficients) : Bool := signBit (payloadBits ω) j 0

def magnitudeCircuit (p : Layout) (κ : Nat) (j : Fin p.coefficients) :
    Circuit (inputs p κ) (SourceEncoding.magnitudeWidth p.radius) :=
  (SourceCircuit.magnitudeCircuit p.radius j (0 : Fin 1)).relabel (sourceInputMap p κ)
def signCircuit (p : Layout) (κ : Nat) (j : Fin p.coefficients) : Circuit (inputs p κ) 1 :=
  (SourceCircuit.signCircuit p.radius j (0 : Fin 1)).relabel (sourceInputMap p κ)

@[simp] theorem magnitudeCircuit_eval (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) (j : Fin p.coefficients) :
    (magnitudeCircuit p κ j).eval (rawInputs p bits ω) = magnitudeBits (payloadBits ω) j 0 := by
  simp [magnitudeCircuit]
@[simp] theorem signCircuit_eval (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) (j : Fin p.coefficients) :
    (signCircuit p κ j).eval (rawInputs p bits ω) 0 = witnessSign ω j := by
  simp [signCircuit, witnessSign]
@[simp] theorem magnitudeCircuit_gates (p : Layout) (κ : Nat) (j : Fin p.coefficients) :
    (magnitudeCircuit p κ j).gates = 0 := by simp [magnitudeCircuit]
@[simp] theorem signCircuit_gates (p : Layout) (κ : Nat) (j : Fin p.coefficients) :
    (signCircuit p κ j).gates = 0 := by simp [signCircuit]

/-- Both factors are input-selected words, never hardwired matrix entries. -/
def productCircuit (p : Layout) (κ : Nat) (i : Fin p.rows) (j : Fin p.coefficients) :
    Circuit (inputs p κ) (fieldWidth p + SourceEncoding.magnitudeWidth p.radius) :=
  ((fieldCircuit p κ (matrixField i j)).fanout
    ((magnitudeCircuit p κ j).fanout (Circuit.select (fun _ : Fin 1 => zero p κ)))).comp
      (Circuit.multiply (fieldWidth p) (SourceEncoding.magnitudeWidth p.radius))

theorem productCircuit_value (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) (i : Fin p.rows) (j : Fin p.coefficients) :
    wordValue ((productCircuit p κ i j).eval (rawInputs p bits ω)) =
      readField (rawPrefix p bits) (matrixField i j) * witnessMagnitude ω j := by
  simp only [productCircuit, Circuit.eval_comp, Circuit.eval_fanout, fieldCircuit_eval,
    magnitudeCircuit_eval, Circuit.eval_select]
  have hz : rawInputs p bits ω ∘ (fun _ : Fin 1 => zero p κ) = fun _ => false := by funext k; simp
  rw [hz]
  change wordValue ((Circuit.multiply _ _).eval (mulInputs _ _ false)) = _
  rw [Circuit.multiply_value, ← readField_eq_wordValue]
  rfl

def productCost (p : Layout) : Nat :=
  21 * SourceEncoding.magnitudeWidth p.radius *
    (fieldWidth p + SourceEncoding.magnitudeWidth p.radius + 1)

theorem productCircuit_gates_le (p : Layout) (κ : Nat) (i : Fin p.rows) (j : Fin p.coefficients) :
    (productCircuit p κ i j).gates ≤ productCost p := by
  simpa [productCircuit, productCost] using
    Circuit.gates_multiply (fieldWidth p) (SourceEncoding.magnitudeWidth p.radius)

/-- Mask before accumulating, so unsigned additions are exact on arbitrary inputs. -/
def signedTerm (p : Layout) (κ : Nat) (i : Fin p.rows) (negative : Bool) (j : Fin p.coefficients) :
    Circuit (inputs p κ) (rowWidth p) :=
  Circuit.zeroExtend (one p κ)
    (Circuit.mask (productCircuit p κ i j)
      (if negative then signCircuit p κ j else (signCircuit p κ j).comp Circuit.not))
    (rowWidth p) (by unfold rowWidth; omega)

theorem signedTerm_value (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) (i : Fin p.rows)
    (negative : Bool) (j : Fin p.coefficients) :
    wordValue ((signedTerm p κ i negative j).eval (rawInputs p bits ω)) =
      if witnessSign ω j = negative then
        readField (rawPrefix p bits) (matrixField i j) * witnessMagnitude ω j else 0 := by
  rw [signedTerm, Circuit.zeroExtend_value _ _ _ _ _ (rawInputs_one p bits ω), Circuit.mask_value]
  cases negative <;> cases hs : witnessSign ω j <;> simp [hs, productCircuit_value]

def termCost (p : Layout) : Nat :=
  productCost p + 2*(fieldWidth p + SourceEncoding.magnitudeWidth p.radius) + 2

theorem signedTerm_gates_le (p : Layout) (κ : Nat) (i : Fin p.rows)
    (negative : Bool) (j : Fin p.coefficients) :
    (signedTerm p κ i negative j).gates ≤ termCost p := by
  have h := productCircuit_gates_le p κ i j
  cases negative <;> simp [signedTerm, termCost] <;> omega

def rowSummands (p : Layout) (κ : Nat) (i : Fin p.rows) (negative : Bool) :
    Fin (p.coefficients+1) → Circuit (inputs p κ) (rowWidth p) :=
  Fin.lastCases
    (if negative then Circuit.zeroExtend (one p κ) (fieldCircuit p κ (targetField i))
      (rowWidth p) (by unfold rowWidth; omega)
     else Circuit.constWord (one p κ) (rowWidth p) 0)
    (signedTerm p κ i negative)

def rowTotal (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) (i : Fin p.rows) (negative : Bool) : Nat :=
  signedSum (fun j => readField (rawPrefix p bits) (matrixField i j))
    (witnessMagnitude ω) (witnessSign ω) negative +
      if negative then readField (rawPrefix p bits) (targetField i) else 0

theorem rowSummands_value (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) (i : Fin p.rows) (negative : Bool) :
    (∑ j, wordValue ((rowSummands p κ i negative j).eval (rawInputs p bits ω))) =
      rowTotal p bits ω i negative := by
  rw [Fin.sum_univ_castSucc]
  simp only [rowSummands, Fin.lastCases_castSucc, Fin.lastCases_last, signedTerm_value]
  cases negative <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · rw [Circuit.constWord_value _ _ _ _ (rawInputs_one p bits ω) (by positivity)]
    rfl
  · rw [Circuit.zeroExtend_value _ _ _ _ _ (rawInputs_one p bits ω), fieldCircuit_value]
    rfl

/-- The bound uses physical widths, so malformed residues and magnitudes cannot overflow. -/
theorem rowTotal_lt (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) (i : Fin p.rows) (negative : Bool) :
    rowTotal p bits ω i negative < 2 ^ rowWidth p := by
  rw [← rowSummands_value p bits ω i negative]
  apply sum_lt_pow_width _ (b := fieldWidth p + SourceEncoding.magnitudeWidth p.radius) _
    (by unfold rowWidth; omega)
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [rowSummands, Fin.lastCases_last]
    cases negative <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · rw [Circuit.constWord_value _ _ _ _ (rawInputs_one p bits ω) (by positivity)]
      positivity
    · rw [Circuit.zeroExtend_value _ _ _ _ _ (rawInputs_one p bits ω), fieldCircuit_value]
      exact lt_of_lt_of_le (decodeNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega))
  · simp only [rowSummands, Fin.lastCases_castSucc, signedTerm_value]
    split
    · rw [pow_add]
      exact Nat.mul_lt_mul'' (decodeNat_lt _) (coefficientMagnitude_lt (payloadBits ω) k 0)
    · positivity

def rowSumCircuit (p : Layout) (κ : Nat) (i : Fin p.rows) (negative : Bool) :
    Circuit (inputs p κ) (rowWidth p) := Circuit.sumWords (one p κ) (rowSummands p κ i negative)

theorem rowSumCircuit_value (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) (i : Fin p.rows) (negative : Bool) :
    wordValue ((rowSumCircuit p κ i negative).eval (rawInputs p bits ω)) = rowTotal p bits ω i negative := by
  rw [rowSumCircuit, Circuit.sumWords_value _ _ _ (rawInputs_one p bits ω) (by
    rw [rowSummands_value]; exact rowTotal_lt p bits ω i negative), rowSummands_value]

/-- The two exact unsigned sums are reduced by binary long division. -/
def rowCircuit (p : Layout) (κ : Nat) (i : Fin p.rows) : Circuit (inputs p κ) 1 :=
  Circuit.checkEQ (one p κ)
    (Circuit.modWord (one p κ) (rowSumCircuit p κ i false) (fieldWidth p) p.q)
    (Circuit.modWord (one p κ) (rowSumCircuit p κ i true) (fieldWidth p) p.q)

theorem rowCircuit_eval (p : Layout) {κ : Nat} (hq : 0 < p.q) (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) (i : Fin p.rows) :
    (rowCircuit p κ i).eval (rawInputs p bits ω) 0 = true ↔
      Int.ModEq (p.q : Int)
        ((candidate p bits).matrix.mulVec (KEWitnessEncoding.decode p.radius ω) i)
        ((candidate p bits).target i) := by
  have hqfit : p.q ≤ 2 ^ fieldWidth p := by have := public_bound p; omega
  rw [rowCircuit, Circuit.eval_checkEQ _ _ _ _ (rawInputs_one p bits ω)]
  rw [Circuit.modWord_value _ _ _ _ _ (rawInputs_one p bits ω) hq hqfit,
    Circuit.modWord_value _ _ _ _ _ (rawInputs_one p bits ω) hq hqfit,
    rowSumCircuit_value, rowSumCircuit_value]
  have hd (j : Fin p.coefficients) : KEWitnessEncoding.decode p.radius ω j =
      if witnessSign ω j then -(witnessMagnitude ω j : Int) else (witnessMagnitude ω j : Int) := by
    change SourceEncoding.decode p.radius (toBinaryWord (payloadBits ω)) j 0 = _
    rw [source_decode]
    rfl
  simp only [candidate, rawCandidate, Matrix.mulVec, dotProduct, hd]
  rw [signed_dot_split, signed_mod_iff]
  simp [rowTotal]

/-- All matrix rows, including every raw input assignment. -/
def rowsCircuit (p : Layout) (κ : Nat) : Circuit (inputs p κ) 1 :=
  Circuit.all (one p κ) (rowCircuit p κ)

theorem rowsCircuit_eval (p : Layout) {κ : Nat} (hq : 0 < p.q) (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    (rowsCircuit p κ).eval (rawInputs p bits ω) 0 = true ↔
      ∀ i, Int.ModEq (p.q : Int)
        ((candidate p bits).matrix.mulVec (KEWitnessEncoding.decode p.radius ω) i)
        ((candidate p bits).target i) := by
  rw [rowsCircuit, Circuit.eval_all _ _ _ (rawInputs_one p bits ω)]
  simp only [rowCircuit_eval p hq bits ω]

theorem rowSummands_gates_le (p : Layout) (κ : Nat) (i : Fin p.rows)
    (negative : Bool) (j : Fin (p.coefficients+1)) :
    (rowSummands p κ i negative j).gates ≤ termCost p := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · cases negative <;> simp [rowSummands, termCost]
  · simpa [rowSummands] using signedTerm_gates_le p κ i negative k

def rowSumCost (p : Layout) : Nat :=
  (p.coefficients+1) * (termCost p + 1 + 19 * rowWidth p) + 1

theorem rowSumCircuit_gates_le (p : Layout) (κ : Nat) (i : Fin p.rows) (negative : Bool) :
    (rowSumCircuit p κ i negative).gates ≤ rowSumCost p := by
  exact Circuit.gates_sumWords_le _ _ (termCost p) (rowSummands_gates_le p κ i negative)

def rowModCost (p : Layout) : Nat :=
  rowSumCost p + 1 + rowWidth p * (48*(fieldWidth p+1)+2)
def rowCost (p : Layout) : Nat := 4*rowModCost p + 40*(fieldWidth p+1) + 2

theorem rowCircuit_gates_le (p : Layout) (κ : Nat) (i : Fin p.rows) :
    (rowCircuit p κ i).gates ≤ rowCost p := by
  simp only [rowCircuit, Circuit.gates_checkEQ, Circuit.gates_modWord]
  have hp := rowSumCircuit_gates_le p κ i false
  have hn := rowSumCircuit_gates_le p κ i true
  unfold rowCost rowModCost
  omega

def rowsCost (p : Layout) : Nat := p.rows * (rowCost p + 2)

theorem rowsCircuit_gates_le (p : Layout) (κ : Nat) :
    (rowsCircuit p κ).gates ≤ rowsCost p := by
  rw [rowsCircuit, Circuit.gates_all]
  have hs : (∑ i : Fin p.rows, (rowCircuit p κ i).gates) ≤ p.rows * rowCost p := by
    calc
      _ ≤ ∑ _i : Fin p.rows, rowCost p := Finset.sum_le_sum (fun i _ => rowCircuit_gates_le p κ i)
      _ = _ := by simp
  unfold rowsCost
  nlinarith

end NuSeal.KERelationCircuit
