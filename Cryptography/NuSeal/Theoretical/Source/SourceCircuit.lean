import Theoretical.Source.SourceCircuitChecks
import Theoretical.Source.SourceCircuitSums
import Theoretical.Source.SourceCircuitSemantics
import Theoretical.Source.SourceCircuitBounds
import Theoretical.Circuits.NandMultiply
import Theoretical.Circuits.UniversalNandCoverage

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# The original fixed-width source verifier as a polynomial NAND DAG

The raw input is exactly the row-major sign-and-little-endian-magnitude source
word. Two explicit public constant slots are pinned by the existing compiler.
No semantic correctness property is stored in the circuit data.
-/
set_option maxHeartbeats 2000000

namespace NuSeal.SourceCircuit
open NandArithmetic SourceEncoding SourceCircuitSemantics Compiler
open scoped BigOperators

abbrev inputs (r d B : Nat) : Nat := SourceEncoding.bitLength r d B + 2

def one (r d B : Nat) : Fin (inputs r d B) := (1 : Fin 2).natAdd (SourceEncoding.bitLength r d B)

def rawInputs {r d B : Nat} (x : Fin (SourceEncoding.bitLength r d B) → Bool) : Fin (inputs r d B) → Bool :=
  Fin.append x (fun i : Fin 2 => i.val == 1)

@[simp] theorem rawInputs_one {r d B : Nat} (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    rawInputs x (one r d B) = true := by simp [rawInputs, one, Fin.append]

@[simp] theorem rawInputs_raw {r d B : Nat} (x : Fin (SourceEncoding.bitLength r d B) → Bool)
    (i : Fin (SourceEncoding.bitLength r d B)) : rawInputs x (i.castAdd 2) = x i := by
  simp [rawInputs, Fin.append]

/-- Width grows linearly in the number of coefficients and magnitude bits. -/
def workWidth (r d B : Nat) : Nat := 2 * magnitudeWidth B + r * d + r + 2

theorem magnitudeWidth_le_workWidth (r d B : Nat) : magnitudeWidth B ≤ workWidth r d B := by
  unfold workWidth
  omega

theorem workWidth_pos (r d B : Nat) : 0 < workWidth r d B := by unfold workWidth; omega

def magnitudeCircuit {r d : Nat} (B : Nat) (i : Fin r) (k : Fin d) :
    Circuit (inputs r d B) (magnitudeWidth B) :=
  Circuit.select (fun j => (coefficientBitIndex i k j.succ).castAdd 2)

def signCircuit {r d : Nat} (B : Nat) (i : Fin r) (k : Fin d) : Circuit (inputs r d B) 1 :=
  Circuit.select (fun _ => (coefficientBitIndex i k 0).castAdd 2)

@[simp] theorem magnitudeCircuit_eval {r d B : Nat} (i : Fin r) (k : Fin d)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (magnitudeCircuit B i k).eval (rawInputs x) = magnitudeBits x i k := by
  funext j
  simp [magnitudeCircuit, magnitudeBits]

@[simp] theorem signCircuit_eval {r d B : Nat} (i : Fin r) (k : Fin d)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (signCircuit B i k).eval (rawInputs x) 0 = signBit x i k := by
  simp [signCircuit, signBit]

@[simp] theorem magnitudeCircuit_gates {r d : Nat} (B : Nat) (i : Fin r) (k : Fin d) :
    (magnitudeCircuit B i k).gates = 0 := rfl
@[simp] theorem signCircuit_gates {r d : Nat} (B : Nat) (i : Fin r) (k : Fin d) :
    (signCircuit B i k).gates = 0 := rfl

/-- Reject both oversized magnitudes and negative zero. -/
def canonicalCoefficient {r d : Nat} (B : Nat) (i : Fin r) (k : Fin d) :
    Circuit (inputs r d B) 1 :=
  let o := one r d B
  let mag := magnitudeCircuit B i k
  let bound := Circuit.checkLE o mag (Circuit.constWord o (magnitudeWidth B) B)
  let zero := Circuit.checkLE o mag (Circuit.constWord o (magnitudeWidth B) 0)
  let validSign := ((signCircuit B i k).fanout zero).comp Circuit.nand
  (bound.fanout validSign).comp Circuit.and

/-- All original coefficient slots, including every raw invalid encoding. -/
def canonicalCircuit {r d : Nat} (B : Nat) : Circuit (inputs r d B) 1 :=
  Circuit.all (one r d B) (fun ik : Fin (r * d) =>
    canonicalCoefficient B (finProdFinEquiv.symm ik).1 (finProdFinEquiv.symm ik).2)



theorem canonicalCoefficient_eval {r d B : Nat} (i : Fin r) (k : Fin d)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (canonicalCoefficient B i k).eval (rawInputs x) 0 = true ↔
      coefficientMagnitude x i k ≤ B ∧
      (signBit x i k = true → coefficientMagnitude x i k ≠ 0) := by
  simp only [canonicalCoefficient, Circuit.eval_comp, Circuit.eval_and, Circuit.eval_fanout, Circuit.eval_nand, Fin.append, Fin.addCases]
  change ((Circuit.checkLE (one r d B) (magnitudeCircuit B i k)
      (Circuit.constWord (one r d B) (magnitudeWidth B) B)).eval (rawInputs x) 0 &&
    !((signCircuit B i k).eval (rawInputs x) 0 &&
      (Circuit.checkLE (one r d B) (magnitudeCircuit B i k)
        (Circuit.constWord (one r d B) (magnitudeWidth B) 0)).eval (rawInputs x) 0)) = true ↔ _
  rw [Bool.and_eq_true, Circuit.eval_checkLE _ _ _ _ (rawInputs_one x)]
  rw [Circuit.constWord_value _ _ _ _ (rawInputs_one x) (radius_lt_two_pow_width B)]
  simp only [magnitudeCircuit_eval, signCircuit_eval]
  change (coefficientMagnitude x i k ≤ B ∧ _) ↔ _
  have hz := Circuit.eval_checkLE (one r d B) (magnitudeCircuit B i k)
    (Circuit.constWord (one r d B) (magnitudeWidth B) 0) (rawInputs x) (rawInputs_one x)
  rw [Circuit.constWord_value _ _ _ _ (rawInputs_one x) (by positivity),
    magnitudeCircuit_eval] at hz
  change (_ = true ↔ coefficientMagnitude x i k ≤ 0) at hz
  cases hs : signBit x i k <;>
    cases hc : (Circuit.checkLE (one r d B) (magnitudeCircuit B i k)
      (Circuit.constWord (one r d B) (magnitudeWidth B) 0)).eval (rawInputs x) 0 <;>
    simp [hc] at hz ⊢ <;> omega

@[simp] theorem canonicalCoefficient_gates {r d : Nat} (B : Nat) (i : Fin r) (k : Fin d) :
    (canonicalCoefficient B i k).gates = 40 * magnitudeWidth B + 5 := by
  simp [canonicalCoefficient]
  omega

theorem canonicalCircuit_eval {r d B : Nat} (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (canonicalCircuit (r := r) (d := d) B).eval (rawInputs x) 0 = true ↔
      ∀ i k, coefficientMagnitude x i k ≤ B ∧
        (signBit x i k = true → coefficientMagnitude x i k ≠ 0) := by
  rw [canonicalCircuit, Circuit.eval_all _ _ _ (rawInputs_one x)]
  simp only [canonicalCoefficient_eval]
  constructor
  · intro h i k
    simpa using h (finProdFinEquiv (i, k))
  · intro h ik
    exact h _ _

@[simp] theorem canonicalCircuit_gates (r d B : Nat) :
    (canonicalCircuit (r := r) (d := d) B).gates = r * d * (40 * magnitudeWidth B + 7) := by
  simp [canonicalCircuit]
  ring

/-- A source magnitude selected by its public matrix bit and one sign. -/
def rowTerm {r d t : Nat} (B : Nat) (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) (negative : Bool) (i : Fin r) :
    Circuit (inputs r d B) (workWidth r d B) :=
  if S j i = 1 then
    Circuit.zeroExtend (one r d B)
      (Circuit.mask (magnitudeCircuit B i k)
        (if negative then signCircuit B i k else (signCircuit B i k).comp Circuit.not))
      (workWidth r d B) (magnitudeWidth_le_workWidth r d B)
  else Circuit.constWord (one r d B) (workWidth r d B) 0

theorem rowTerm_value {r d t B : Nat} (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) (negative : Bool) (i : Fin r)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    wordValue ((rowTerm B S j k negative i).eval (rawInputs x)) =
      if S j i = 1 ∧ signBit x i k = negative then coefficientMagnitude x i k else 0 := by
  by_cases hS : S j i = 1
  · simp only [rowTerm, hS, ↓reduceIte]
    rw [Circuit.zeroExtend_value _ _ _ _ _ (rawInputs_one x), Circuit.mask_value]
    cases negative <;> cases hs : signBit x i k <;>
      simp [hs, coefficientMagnitude]
  · simp only [rowTerm, hS, ↓reduceIte, false_and]
    exact Circuit.constWord_value _ _ _ _ (rawInputs_one x) (by positivity)

theorem rowTerm_gates_le {r d t : Nat} (B : Nat) (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) (negative : Bool) (i : Fin r) :
    (rowTerm B S j k negative i).gates ≤ 2 * magnitudeWidth B + 2 := by
  unfold rowTerm
  split
  · cases negative
    · simp
      omega
    · simp
  · simp

/-- Include the integer right-hand side as one extra negative-side summand. -/
def rowSummands {r d t : Nat} (B : Nat) (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) (negative : Bool) :
    Fin (r + 1) → Circuit (inputs r d B) (workWidth r d B) :=
  Fin.lastCases
    (Circuit.constWord (one r d B) (workWidth r d B)
      (if negative && decide (k.val = 0) then 1 else 0))
    (rowTerm B S j k negative)

def rowSumCircuit {r d t : Nat} (B : Nat) (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) (negative : Bool) :
    Circuit (inputs r d B) (workWidth r d B) :=
  Circuit.sumWords (one r d B) (rowSummands B S j k negative)

def rowCircuit {r d t : Nat} (B : Nat) (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) : Circuit (inputs r d B) 1 :=
  Circuit.checkEQ (one r d B) (rowSumCircuit B S j k false) (rowSumCircuit B S j k true)

def rowsCircuit {r d t : Nat} (B : Nat) (S : Fin t → Fin r → Int) :
    Circuit (inputs r d B) 1 :=
  Circuit.all (one r d B) (fun jk : Fin (t * d) =>
    rowCircuit B S (finProdFinEquiv.symm jk).1 (finProdFinEquiv.symm jk).2)




def rowTotal {r d t B : Nat} (S : Fin t → Fin r → Int)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) (j : Fin t) (k : Fin d)
    (negative : Bool) : Nat :=
  if negative then negativeRowSum S x j k + (if k.val = 0 then 1 else 0)
  else positiveRowSum S x j k

theorem rowSummands_value {r d t B : Nat} (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) (negative : Bool) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (∑ i, wordValue ((rowSummands B S j k negative i).eval (rawInputs x))) =
      rowTotal S x j k negative := by
  rw [Fin.sum_univ_castSucc]
  simp only [rowSummands, Fin.lastCases_castSucc, Fin.lastCases_last, rowTerm_value]
  rw [Circuit.constWord_value _ _ _ _ (rawInputs_one x) (by
    have hp : 1 < 2 ^ workWidth r d B := Nat.one_lt_two_pow (workWidth_pos r d B).ne'
    split <;> omega)]
  cases negative <;> simp [rowTotal, positiveRowSum, negativeRowSum]

theorem rowTotal_lt {r d t B : Nat} (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) (negative : Bool) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    rowTotal S x j k negative < 2 ^ workWidth r d B := by
  cases negative
  · exact positiveRowSum_lt_workWidth S x j k
  · exact negativeRowSum_rhs_lt_workWidth S x j k

theorem rowSumCircuit_value {r d t B : Nat} (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) (negative : Bool) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    wordValue ((rowSumCircuit B S j k negative).eval (rawInputs x)) =
      rowTotal S x j k negative := by
  rw [rowSumCircuit, Circuit.sumWords_value _ _ _ (rawInputs_one x) (by
    rw [rowSummands_value]
    exact rowTotal_lt S j k negative x), rowSummands_value]

theorem rowCircuit_eval {r d t B : Nat} (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (rowCircuit B S j k).eval (rawInputs x) 0 = true ↔
      positiveRowSum S x j k = negativeRowSum S x j k + (if k.val = 0 then 1 else 0) := by
  rw [rowCircuit, Circuit.eval_checkEQ _ _ _ _ (rawInputs_one x)]
  simp [rowSumCircuit_value, rowTotal]

theorem rowsCircuit_eval {r d t B : Nat} (S : Fin t → Fin r → Int)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (rowsCircuit (d := d) B S).eval (rawInputs x) 0 = true ↔
      ∀ j k, positiveRowSum S x j k = negativeRowSum S x j k + (if k.val = 0 then 1 else 0) := by
  rw [rowsCircuit, Circuit.eval_all _ _ _ (rawInputs_one x)]
  simp only [rowCircuit_eval]
  constructor
  · intro h j k
    simpa using h (finProdFinEquiv (j, k))
  · intro h jk
    exact h _ _

theorem rowSummands_gates_le {r d t : Nat} (B : Nat) (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) (negative : Bool) (i : Fin (r + 1)) :
    (rowSummands B S j k negative i).gates ≤ 2 * magnitudeWidth B + 2 := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp [rowSummands]
  · simpa [rowSummands] using rowTerm_gates_le B S j k negative a

def rowSumCost (r d B : Nat) : Nat :=
  (r + 1) * (2 * magnitudeWidth B + 3 + 19 * workWidth r d B) + 1

theorem rowSumCircuit_gates_le {r d t : Nat} (B : Nat) (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) (negative : Bool) :
    (rowSumCircuit B S j k negative).gates ≤ rowSumCost r d B := by
  unfold rowSumCircuit rowSumCost
  convert Circuit.gates_sumWords_le (one r d B) (rowSummands B S j k negative)
    (2 * magnitudeWidth B + 2) (rowSummands_gates_le B S j k negative) using 1

def rowCost (r d B : Nat) : Nat := 4 * rowSumCost r d B + 40 * workWidth r d B + 2

theorem rowCircuit_gates_le {r d t : Nat} (B : Nat) (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) : (rowCircuit B S j k).gates ≤ rowCost r d B := by
  simp only [rowCircuit, Circuit.gates_checkEQ]
  have hp := rowSumCircuit_gates_le B S j k false
  have hn := rowSumCircuit_gates_le B S j k true
  unfold rowCost
  omega

theorem rowsCircuit_gates_le {r d t : Nat} (B : Nat) (S : Fin t → Fin r → Int) :
    (rowsCircuit (d := d) B S).gates ≤ t * d * (rowCost r d B + 2) := by
  rw [rowsCircuit, Circuit.gates_all]
  have hsum : (∑ jk : Fin (t*d),
      (rowCircuit B S (finProdFinEquiv.symm jk).1 (finProdFinEquiv.symm jk).2).gates) ≤
      t*d*rowCost r d B := by
    calc
      _ ≤ ∑ _jk : Fin (t*d), rowCost r d B := Finset.sum_le_sum (fun _ _ => rowCircuit_gates_le B S _ _)
      _ = _ := by simp
  nlinarith




/-- Schoolbook square of an original magnitude, extended without overflow. -/
def squareCircuit {r d : Nat} (B : Nat) (i : Fin r) (k : Fin d) :
    Circuit (inputs r d B) (workWidth r d B) :=
  let m := magnitudeCircuit B i k
  let z := Circuit.not.relabel (fun _ => one r d B)
  let square := (m.fanout (m.fanout z)).comp (Circuit.multiply (magnitudeWidth B) (magnitudeWidth B))
  Circuit.zeroExtend (one r d B) square (workWidth r d B) (by unfold workWidth; omega)

theorem squareCircuit_value {r d B : Nat} (i : Fin r) (k : Fin d)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    wordValue ((squareCircuit B i k).eval (rawInputs x)) = coefficientMagnitude x i k ^ 2 := by
  rw [squareCircuit, Circuit.zeroExtend_value _ _ _ _ _ (rawInputs_one x)]
  simp only [Circuit.eval_comp, Circuit.eval_fanout, magnitudeCircuit_eval, Circuit.eval_relabel]
  have hz : Circuit.not.eval (rawInputs x ∘ fun _ : Fin 1 => one r d B) = fun _ => false := by
    funext j
    simp
  rw [hz]
  change wordValue ((Circuit.multiply (magnitudeWidth B) (magnitudeWidth B)).eval
    (mulInputs (magnitudeBits x i k) (magnitudeBits x i k) false)) = _
  rw [Circuit.multiply_value]
  simp [coefficientMagnitude, pow_two]

def squareCost (B : Nat) : Nat := 21 * magnitudeWidth B * (2 * magnitudeWidth B + 1) + 2

theorem squareCircuit_gates_le {r d : Nat} (B : Nat) (i : Fin r) (k : Fin d) :
    (squareCircuit B i k).gates ≤ squareCost B := by
  simp only [squareCircuit, Circuit.gates_zeroExtend, Circuit.gates_comp, Circuit.gates_fanout,
    magnitudeCircuit_gates, Circuit.gates_relabel, Circuit.gates_not]
  have h := Circuit.gates_multiply (magnitudeWidth B) (magnitudeWidth B)
  simp only [← two_mul] at h
  unfold squareCost
  omega

def normSummands {r d : Nat} (B : Nat) :
    Fin (r*d) → Circuit (inputs r d B) (workWidth r d B) := fun ik =>
  squareCircuit B (finProdFinEquiv.symm ik).1 (finProdFinEquiv.symm ik).2

theorem normSummands_value {r d B : Nat} (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (∑ i, wordValue ((normSummands (r := r) (d := d) B i).eval (rawInputs x))) = normSqNat x := by
  simp only [normSummands, squareCircuit_value]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun ik : Fin r × Fin d => coefficientMagnitude x ik.1 ik.2 ^ 2),
    Fintype.sum_prod_type]
  rfl

def normSumCircuit {r d : Nat} (B : Nat) : Circuit (inputs r d B) (workWidth r d B) :=
  Circuit.sumWords (one r d B) (normSummands B)

theorem normSumCircuit_value {r d B : Nat} (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    wordValue ((normSumCircuit (r := r) (d := d) B).eval (rawInputs x)) = normSqNat x := by
  rw [normSumCircuit, Circuit.sumWords_value _ _ _ (rawInputs_one x) (by
    rw [normSummands_value]
    exact normSqNat_lt_workWidth x), normSummands_value]

def normCircuit {r d : Nat} (B F : Nat) : Circuit (inputs r d B) 1 :=
  Circuit.checkLE (one r d B) (normSumCircuit B)
    (Circuit.constWord (one r d B) (workWidth r d B) (thresholdNat B F))

theorem normCircuit_eval {r d B : Nat} (F : Nat) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (normCircuit (r := r) (d := d) B F).eval (rawInputs x) 0 = true ↔ normSqNat x ≤ thresholdNat B F := by
  rw [normCircuit, Circuit.eval_checkLE _ _ _ _ (rawInputs_one x), normSumCircuit_value,
    Circuit.constWord_value _ _ _ _ (rawInputs_one x) (show thresholdNat B F < 2 ^ workWidth r d B from thresholdNat_lt_workWidth r d B F)]

def normCost (r d B : Nat) : Nat :=
  r*d*(squareCost B + 1 + 19 * workWidth r d B) + 2 + 20 * workWidth r d B

theorem normCircuit_gates_le (r d B F : Nat) :
    (normCircuit (r := r) (d := d) B F).gates ≤ normCost r d B := by
  simp only [normCircuit, Circuit.gates_checkLE, Circuit.gates_constWord]
  have h := Circuit.gates_sumWords_le (one r d B) (normSummands (r := r) (d := d) B)
    (squareCost B) (fun _ => squareCircuit_gates_le B _ _)
  unfold normSumCircuit normCost
  omega

/-- The complete original source checker; only public dimensions fix its widths. -/
def circuit {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int) : Circuit (inputs r d B) 1 :=
  ((canonicalCircuit B).fanout
    (((rowsCircuit B S).fanout (normCircuit B F)).comp Circuit.and)).comp Circuit.and

/-- Exact Boolean refinement on every raw source string, including invalid encodings. -/
theorem circuit_eval_iff {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (circuit (d := d) B F S).eval (rawInputs x) 0 = true ↔
      sourceVerifier B F S (toBinaryWord x) = true := by
  rw [circuit, Circuit.eval_andPair, Circuit.eval_andPair,
    Bool.and_eq_true, Bool.and_eq_true, canonicalCircuit_eval, rowsCircuit_eval, normCircuit_eval]
  exact (SourceCircuitSemantics.sourceVerifier_iff B F S hS x).symm

theorem circuit_eval {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (circuit (d := d) B F S).eval (rawInputs x) 0 = sourceVerifier B F S (toBinaryWord x) := by
  exact Bool.eq_iff_iff.mpr (circuit_eval_iff B F S hS x)

/-- An explicit polynomial in r, d, t, and b=ceil(log2(B+1)); independent of S and F. -/
def sourcePad (r d t B : Nat) : Nat :=
  r*d*(40*magnitudeWidth B+7) + t*d*(rowCost r d B+2) + normCost r d B + 4

theorem circuit_gates_le {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int) :
    (circuit (d := d) B F S).gates ≤ sourcePad r d t B := by
  simp only [circuit, Circuit.gates_comp, Circuit.gates_fanout, Circuit.gates_and,
    canonicalCircuit_gates]
  have hrow := rowsCircuit_gates_le (d := d) B S
  have hnorm := normCircuit_gates_le r d B F
  unfold sourcePad
  omega

/-- Refinement stated directly on the original ZMod 2 bit domain. -/
theorem circuit_eval_binaryWord {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) (u : BinaryWord (SourceEncoding.bitLength r d B)) :
    (circuit (d := d) B F S).eval (rawInputs (fun i => bitToBool (u i))) 0 =
      sourceVerifier B F S u := by
  simpa only [toBinaryWord_bitToBool] using circuit_eval B F S hS (fun i => bitToBool (u i))

/-- The resource expression expands using only addition and multiplication in
r,d,t and the magnitude width. No value of S or F appears. -/
theorem sourcePad_polynomial (r d t B : Nat) :
    sourcePad r d t B =
      r*d*(40*magnitudeWidth B+7) +
      t*d*(4*((r+1)*(2*magnitudeWidth B+3+19*(2*magnitudeWidth B+r*d+r+2))+1) +
        40*(2*magnitudeWidth B+r*d+r+2)+4) +
      r*d*(21*magnitudeWidth B*(2*magnitudeWidth B+1)+3+
        19*(2*magnitudeWidth B+r*d+r+2)) +
      20*(2*magnitudeWidth B+r*d+r+2)+6 := by
  unfold sourcePad rowCost rowSumCost normCost squareCost workWidth
  ring

/-- Gate capacity is public and the same for every binary matrix of these dimensions. -/
theorem uniform_gate_capacity {r d t : Nat} (B F F' : Nat)
    (S S' : Fin t → Fin r → Int) :
    (circuit (d := d) B F S).gates ≤ sourcePad r d t B ∧
    (circuit (d := d) B F' S').gates ≤ sourcePad r d t B :=
  ⟨circuit_gates_le B F S, circuit_gates_le B F' S'⟩

end NuSeal.SourceCircuit
