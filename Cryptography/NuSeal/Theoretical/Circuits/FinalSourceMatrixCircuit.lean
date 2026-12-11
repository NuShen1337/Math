import Theoretical.Recovery.FinalRecoveryCircuit

/-! # Fixed NAND source checking on ordinary raw matrix entries
The graph is fixed before the matrix arrives. Charged matrix/sign gates select
row summands. The decoded rows and norm are checked without canonicality.
-/
set_option maxHeartbeats 2000000
namespace NuSeal.FinalSourceMatrixCircuit
open Compiler NandArithmetic SourceEncoding SourceCircuitSemantics
open scoped BigOperators

abbrev matrixLength (t r : Nat) := t * r
abbrev inputs (r d t B : Nat) := matrixLength t r + SourceCircuit.inputs r d B

def matrixBits {t r : Nat} (S : Fin t → Fin r → Int) : Fin (matrixLength t r) → Bool :=
  fun q => decide (S (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 = 1)

def rawInputs {r d t B : Nat} (S : Fin t → Fin r → Int)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) : Fin (inputs r d t B) → Bool :=
  Fin.append (matrixBits S) (SourceCircuit.rawInputs x)

def one (r d t B : Nat) : Fin (inputs r d t B) :=
  (SourceCircuit.one r d B).natAdd (matrixLength t r)

@[simp] theorem rawInputs_one {r d t B : Nat} (S : Fin t → Fin r → Int)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) : rawInputs S x (one r d t B) = true := by
  simp [rawInputs, one]

def magnitudeCircuit {r d t : Nat} (B : Nat) (i : Fin r) (k : Fin d) :
    Circuit (inputs r d t B) (magnitudeWidth B) :=
  (SourceCircuit.magnitudeCircuit B i k).relabel (fun q => q.natAdd (matrixLength t r))

def signCircuit {r d t : Nat} (B : Nat) (i : Fin r) (k : Fin d) :
    Circuit (inputs r d t B) 1 :=
  (SourceCircuit.signCircuit B i k).relabel (fun q => q.natAdd (matrixLength t r))

def entryCircuit {r d t : Nat} (B : Nat) (j : Fin t) (i : Fin r) :
    Circuit (inputs r d t B) 1 :=
  Circuit.select (fun _ => (finProdFinEquiv (j, i)).castAdd (SourceCircuit.inputs r d B))

@[simp] theorem magnitudeCircuit_eval {r d t B : Nat} (S : Fin t → Fin r → Int)
    (i : Fin r) (k : Fin d) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (magnitudeCircuit (t := t) B i k).eval (rawInputs S x) = magnitudeBits x i k := by
  rw [magnitudeCircuit, Circuit.eval_relabel]
  have h : rawInputs S x ∘ (fun q => q.natAdd (matrixLength t r)) = SourceCircuit.rawInputs x := by
    funext q; simp [rawInputs]
  rw [h, SourceCircuit.magnitudeCircuit_eval]

@[simp] theorem signCircuit_eval {r d t B : Nat} (S : Fin t → Fin r → Int)
    (i : Fin r) (k : Fin d) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (signCircuit (t := t) B i k).eval (rawInputs S x) 0 = signBit x i k := by
  rw [signCircuit, Circuit.eval_relabel]
  have h : rawInputs S x ∘ (fun q => q.natAdd (matrixLength t r)) = SourceCircuit.rawInputs x := by
    funext q; simp [rawInputs]
  rw [h, SourceCircuit.signCircuit_eval]

@[simp] theorem entryCircuit_eval {r d t B : Nat} (S : Fin t → Fin r → Int)
    (j : Fin t) (i : Fin r) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (entryCircuit (d := d) B j i).eval (rawInputs S x) 0 = decide (S j i = 1) := by
  simp [entryCircuit, rawInputs, matrixBits]

/-- Matrix and sign selection both occur inside the actual NAND graph. -/
def rowTerm {r d t : Nat} (B : Nat) (j : Fin t) (k : Fin d)
    (negative : Bool) (i : Fin r) : Circuit (inputs r d t B) (SourceCircuit.workWidth r d B) :=
  Circuit.zeroExtend (one r d t B)
    (Circuit.mask (magnitudeCircuit B i k)
      (((entryCircuit B j i).fanout
        (if negative then signCircuit B i k else (signCircuit B i k).comp Circuit.not)).comp Circuit.and))
    (SourceCircuit.workWidth r d B) (SourceCircuit.magnitudeWidth_le_workWidth r d B)

theorem rowTerm_value {r d t B : Nat} (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) (negative : Bool) (i : Fin r)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    wordValue ((rowTerm B j k negative i).eval (rawInputs S x)) =
      if S j i = 1 ∧ signBit x i k = negative then coefficientMagnitude x i k else 0 := by
  rw [rowTerm, Circuit.zeroExtend_value _ _ _ _ _ (rawInputs_one S x), Circuit.mask_value,
    Circuit.eval_andPair, entryCircuit_eval, magnitudeCircuit_eval]
  cases negative <;> cases hs : signBit x i k <;> by_cases hS : S j i = 1 <;>
    simp [hs, hS, coefficientMagnitude]

theorem rowTerm_gates_le {r d t : Nat} (B : Nat) (j : Fin t) (k : Fin d)
    (negative : Bool) (i : Fin r) :
    (rowTerm B j k negative i).gates ≤ 2 * magnitudeWidth B + 4 := by
  cases negative <;> simp [rowTerm, entryCircuit, signCircuit, magnitudeCircuit] <;> omega
def rowSummands {r d t : Nat} (B : Nat)
    (j : Fin t) (k : Fin d) (negative : Bool) :
    Fin (r + 1) → Circuit (inputs r d t B) (SourceCircuit.workWidth r d B) :=
  Fin.lastCases
    (Circuit.constWord (one r d t B) (SourceCircuit.workWidth r d B)
      (if negative && decide (k.val = 0) then 1 else 0))
    (rowTerm B j k negative)

def rowSumCircuit {r d t : Nat} (B : Nat)
    (j : Fin t) (k : Fin d) (negative : Bool) :
    Circuit (inputs r d t B) (SourceCircuit.workWidth r d B) :=
  Circuit.sumWords (one r d t B) (rowSummands (r := r) B j k negative)

def rowCircuit {r d t : Nat} (B : Nat)
    (j : Fin t) (k : Fin d) : Circuit (inputs r d t B) 1 :=
  Circuit.checkEQ (one r d t B) (rowSumCircuit (r := r) B j k false) (rowSumCircuit (r := r) B j k true)

def rowsCircuit {r d t : Nat} (B : Nat) :
    Circuit (inputs r d t B) 1 :=
  Circuit.all (one r d t B) (fun jk : Fin (t * d) =>
    rowCircuit (r := r) B (finProdFinEquiv.symm jk).1 (finProdFinEquiv.symm jk).2)




def rowTotal {r d t B : Nat} (S : Fin t → Fin r → Int)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) (j : Fin t) (k : Fin d)
    (negative : Bool) : Nat :=
  if negative then negativeRowSum S x j k + (if k.val = 0 then 1 else 0)
  else positiveRowSum S x j k

theorem rowSummands_value {r d t B : Nat} (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) (negative : Bool) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (∑ i, wordValue ((rowSummands (r := r) B j k negative i).eval (rawInputs S x))) =
      rowTotal S x j k negative := by
  rw [Fin.sum_univ_castSucc]
  simp only [rowSummands, Fin.lastCases_castSucc, Fin.lastCases_last, rowTerm_value]
  rw [Circuit.constWord_value _ _ _ _ (rawInputs_one S x) (by
    have hp : 1 < 2 ^ SourceCircuit.workWidth r d B := Nat.one_lt_two_pow (SourceCircuit.workWidth_pos r d B).ne'
    split <;> omega)]
  cases negative <;> simp [rowTotal, positiveRowSum, negativeRowSum]

theorem rowTotal_lt {r d t B : Nat} (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) (negative : Bool) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    rowTotal S x j k negative < 2 ^ SourceCircuit.workWidth r d B := by
  cases negative
  · exact positiveRowSum_lt_workWidth S x j k
  · exact negativeRowSum_rhs_lt_workWidth S x j k

theorem rowSumCircuit_value {r d t B : Nat} (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) (negative : Bool) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    wordValue ((rowSumCircuit (r := r) B j k negative).eval (rawInputs S x)) =
      rowTotal S x j k negative := by
  rw [rowSumCircuit, Circuit.sumWords_value _ _ _ (rawInputs_one S x) (by
    rw [rowSummands_value]
    exact rowTotal_lt S j k negative x), rowSummands_value]

theorem rowCircuit_eval {r d t B : Nat} (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (rowCircuit (r := r) B j k).eval (rawInputs S x) 0 = true ↔
      positiveRowSum S x j k = negativeRowSum S x j k + (if k.val = 0 then 1 else 0) := by
  rw [rowCircuit, Circuit.eval_checkEQ _ _ _ _ (rawInputs_one S x)]
  simp [rowSumCircuit_value, rowTotal]

theorem rowsCircuit_eval {r d t B : Nat} (S : Fin t → Fin r → Int)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (rowsCircuit (r := r) (d := d) (t := t) B).eval (rawInputs S x) 0 = true ↔
      ∀ j k, positiveRowSum S x j k = negativeRowSum S x j k + (if k.val = 0 then 1 else 0) := by
  rw [rowsCircuit, Circuit.eval_all _ _ _ (rawInputs_one S x)]
  simp only [rowCircuit_eval]
  constructor
  · intro h j k
    simpa using h (finProdFinEquiv (j, k))
  · intro h jk
    exact h _ _

theorem rowSummands_gates_le {r d t : Nat} (B : Nat)
    (j : Fin t) (k : Fin d) (negative : Bool) (i : Fin (r + 1)) :
    (rowSummands (r := r) B j k negative i).gates ≤ 2 * magnitudeWidth B + 4 := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp [rowSummands]
  · simpa [rowSummands] using rowTerm_gates_le B j k negative a

def rowSumCost (r d B : Nat) : Nat :=
  (r + 1) * (2 * magnitudeWidth B + 5 + 19 * SourceCircuit.workWidth r d B) + 1

theorem rowSumCircuit_gates_le {r d t : Nat} (B : Nat)
    (j : Fin t) (k : Fin d) (negative : Bool) :
    (rowSumCircuit (r := r) B j k negative).gates ≤ rowSumCost r d B := by
  unfold rowSumCircuit rowSumCost
  convert Circuit.gates_sumWords_le (one r d t B) (rowSummands (r := r) B j k negative)
    (2 * magnitudeWidth B + 4) (rowSummands_gates_le B j k negative) using 1

def rowCost (r d B : Nat) : Nat := 4 * rowSumCost r d B + 40 * SourceCircuit.workWidth r d B + 2

theorem rowCircuit_gates_le {r d t : Nat} (B : Nat)
    (j : Fin t) (k : Fin d) : (rowCircuit (r := r) B j k).gates ≤ rowCost r d B := by
  simp only [rowCircuit, Circuit.gates_checkEQ]
  have hp := rowSumCircuit_gates_le (r := r) B j k false
  have hn := rowSumCircuit_gates_le (r := r) B j k true
  unfold rowCost
  omega

theorem rowsCircuit_gates_le {r d t : Nat} (B : Nat) :
    (rowsCircuit (r := r) (d := d) (t := t) B).gates ≤ t * d * (rowCost r d B + 2) := by
  rw [rowsCircuit, Circuit.gates_all]
  have hsum : (∑ jk : Fin (t*d),
      (rowCircuit (r := r) B (finProdFinEquiv.symm jk).1 (finProdFinEquiv.symm jk).2).gates) ≤
      t*d*rowCost r d B := by
    calc
      _ ≤ ∑ _jk : Fin (t*d), rowCost r d B := Finset.sum_le_sum (fun _ _ => rowCircuit_gates_le (r := r) B _ _)
      _ = _ := by simp
  nlinarith




def normCircuit (r d t B F : Nat) : Circuit (inputs r d t B) 1 :=
  (SourceCircuit.normCircuit B F).relabel (fun q => q.natAdd (matrixLength t r))

theorem normCircuit_eval {r d t B : Nat} (F : Nat) (S : Fin t → Fin r → Int)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (normCircuit r d t B F).eval (rawInputs S x) 0 = true ↔ normSqNat x ≤ thresholdNat B F := by
  rw [normCircuit, Circuit.eval_relabel]
  have h : rawInputs S x ∘ (fun q => q.natAdd (matrixLength t r)) = SourceCircuit.rawInputs x := by
    funext q; simp [rawInputs]
  rw [h, SourceCircuit.normCircuit_eval]

/-- Only rows and decoded norm are checked, including on negative-zero words. -/
def circuit (r d t B F : Nat) : Circuit (inputs r d t B) 1 :=
  ((rowsCircuit (r := r) (d := d) (t := t) B).fanout (normCircuit r d t B F)).comp Circuit.and

theorem circuit_core {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (circuit r d t B F).eval (rawInputs S x) 0 = true ↔
      RingEncoding.CoefficientCoreRelation B F S (decode B (toBinaryWord x)) := by
  rw [circuit, Circuit.eval_andPair, Bool.and_eq_true, rowsCircuit_eval, normCircuit_eval]
  unfold RingEncoding.CoefficientCoreRelation
  simp only [row_eq_iff_split S hS x]
  rw [decoded_norm, ← norm_le_threshold_iff, ← normSqNat_cast, ← thresholdNat_cast, Nat.cast_le]

theorem circuit_finalSourceCheck (N : Nat) (hN : 16 ≤ N) {t z : Nat}
    (S : Fin t → Fin (N ^ 2) → Int) (hS : BinaryMatrix S)
    (x : Fin (SourcePaddingCircuit.originalLength N hN) → Bool) :
    (circuit (N ^ 2) 256 t (generatedSourceParameters N hN).radius
      (generatedSourceParameters N hN).scale).eval (rawInputs S x) 0 =
      finalSourceCheck (z := z) (generatedSourceParameters N hN) S
        (decode (generatedSourceParameters N hN).radius (toBinaryWord x)) := by
  apply Bool.eq_iff_iff.mpr
  rw [circuit_core _ _ S hS x]
  exact ⟨finalSourceCheck_complete _ _ _, fun hc =>
    generated_finalSourceCheck_sound N hN S _ (by omega) hS hc⟩

/-- An explicit polynomial with the dynamic source selectors fully charged. -/
def gateBound (r d t B : Nat) : Nat :=
  t * d * (rowCost r d B + 2) + SourceCircuit.normCost r d B + 2

theorem circuit_gates_le (r d t B F : Nat) :
    (circuit r d t B F).gates ≤ gateBound r d t B := by
  simp only [circuit, Circuit.gates_comp, Circuit.gates_fanout, Circuit.gates_and,
    normCircuit, Circuit.gates_relabel]
  have hr := rowsCircuit_gates_le (r := r) (d := d) (t := t) B
  have hn := SourceCircuit.normCircuit_gates_le r d B F
  unfold gateBound
  omega

end NuSeal.FinalSourceMatrixCircuit
