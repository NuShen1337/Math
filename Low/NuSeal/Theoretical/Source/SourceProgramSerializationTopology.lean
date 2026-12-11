import Theoretical.Source.SourcePaddingCircuit

/-!
# Exact structural costs of the original source compiler

These are gate-count identities for the existing circuit constructors. They do
not assert running times, nor do equal counts identify the circuit wiring. In
particular, original source matrix bits change row-term lengths, whereas affine
hash matrix bits and offsets select wires at fixed lengths. These identities
can therefore be used to compute the dynamic offsets of an exact serializer.
-/
set_option maxHeartbeats 2000000

namespace NuSeal.SourceProgramSerializationTopology
open NandArithmetic SourceEncoding
open scoped BigOperators

/-- Number of selected entries of an original integer source row. -/
def selectedWeight {r t : Nat} (S : Fin t → Fin r → Int) (j : Fin t) : Nat :=
  ∑ i, if S j i = 1 then 1 else 0

/-- Hamming weight of one row of the Boolean source descriptor. -/
def rowWeight {r t : Nat} (a : SourcePaddingCircuit.Instance r t) (j : Fin t) : Nat :=
  ∑ i, if a j i then 1 else 0

/-- Hamming weight of a binary descriptor word. -/
def wordWeight {n : Nat} (u : BinaryWord n) : Nat :=
  ∑ i, if bitToBool (u i) then 1 else 0

@[simp] theorem selectedWeight_matrix {r t : Nat}
    (a : SourcePaddingCircuit.Instance r t) (j : Fin t) :
    selectedWeight (SourcePaddingCircuit.matrix a) j = rowWeight a j := by
  apply Finset.sum_congr rfl
  intro i _
  cases h : a j i <;> simp [SourcePaddingCircuit.matrix, h]

/-- The live-entry increment above the one-gate zero-word baseline. -/
def rowTermIncrement (B : Nat) (negative : Bool) : Nat :=
  2 * magnitudeWidth B + if negative then 0 else 1

/-- A zero matrix entry costs one gate even though it produces a constant word. -/
theorem rowTerm_gates_exact {r d t : Nat} (B : Nat) (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) (negative : Bool) (i : Fin r) :
    (SourceCircuit.rowTerm B S j k negative i).gates =
      1 + if S j i = 1 then rowTermIncrement B negative else 0 := by
  by_cases h : S j i = 1 <;> cases negative <;>
    simp [SourceCircuit.rowTerm, h, rowTermIncrement] <;> omega

/-- Boolean source data chooses between the two genuinely different lengths. -/
theorem rowTerm_matrix_gates {r d t : Nat} (B : Nat)
    (a : SourcePaddingCircuit.Instance r t)
    (j : Fin t) (k : Fin d) (negative : Bool) (i : Fin r) :
    (SourceCircuit.rowTerm B (SourcePaddingCircuit.matrix a) j k negative i).gates =
      if a j i then 2 * magnitudeWidth B + (if negative then 1 else 2) else 1 := by
  rw [rowTerm_gates_exact]
  cases h : a j i <;> cases negative <;>
    simp [SourcePaddingCircuit.matrix, h, rowTermIncrement] <;> omega

private theorem sum_if_selected {r t : Nat} (S : Fin t → Fin r → Int)
    (j : Fin t) (q : Nat) :
    (∑ i, if S j i = 1 then q else 0) = selectedWeight S j * q := by
  unfold selectedWeight
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

theorem rowTerms_gates_sum {r d t : Nat} (B : Nat) (S : Fin t → Fin r → Int)
    (j : Fin t) (k : Fin d) (negative : Bool) :
    (∑ i, (SourceCircuit.rowTerm B S j k negative i).gates) =
      r + selectedWeight S j * rowTermIncrement B negative := by
  simp only [rowTerm_gates_exact, Finset.sum_add_distrib]
  rw [sum_if_selected]
  simp

/-- The extra right-hand-side summand costs one gate for every coordinate. -/
theorem rowSummands_gates_sum {r d t : Nat} (B : Nat)
    (S : Fin t → Fin r → Int) (j : Fin t) (k : Fin d) (negative : Bool) :
    (∑ i, (SourceCircuit.rowSummands B S j k negative i).gates) =
      r + selectedWeight S j * rowTermIncrement B negative + 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [SourceCircuit.rowSummands, Fin.lastCases_castSucc, Fin.lastCases_last,
    Circuit.gates_constWord]
  rw [rowTerms_gates_sum]

/-- No row sparsity is optimized away by the serial word accumulator. -/
theorem rowSumCircuit_gates_exact {r d t : Nat} (B : Nat)
    (S : Fin t → Fin r → Int) (j : Fin t) (k : Fin d) (negative : Bool) :
    (SourceCircuit.rowSumCircuit B S j k negative).gates =
      r + selectedWeight S j * rowTermIncrement B negative + 2 +
        (r + 1) * (1 + 19 * SourceCircuit.workWidth r d B) := by
  simp only [SourceCircuit.rowSumCircuit, Circuit.gates_sumWords, rowSummands_gates_sum]

/-- The common part of each equality checker, before selected-entry increments. -/
def rowBase (r d B : Nat) : Nat :=
  4 * r + 10 + 4 * (r + 1) * (1 + 19 * SourceCircuit.workWidth r d B) +
    40 * SourceCircuit.workWidth r d B

theorem rowCircuit_gates_exact {r d t : Nat} (B : Nat)
    (S : Fin t → Fin r → Int) (j : Fin t) (k : Fin d) :
    (SourceCircuit.rowCircuit B S j k).gates =
      rowBase r d B + selectedWeight S j * (8 * magnitudeWidth B + 2) := by
  simp only [SourceCircuit.rowCircuit, Circuit.gates_checkEQ, rowSumCircuit_gates_exact]
  simp [rowBase, rowTermIncrement]
  ring

/-- All coordinates repeat the row's selected-entry cost; conjunction costs two. -/
theorem rowsCircuit_gates_exact {r d t : Nat} (B : Nat)
    (S : Fin t → Fin r → Int) :
    (SourceCircuit.rowsCircuit (d := d) B S).gates =
      t * d * (rowBase r d B + 2) +
        d * (∑ j, selectedWeight S j) * (8 * magnitudeWidth B + 2) := by
  simp only [SourceCircuit.rowsCircuit, Circuit.gates_all, rowCircuit_gates_exact]
  rw [Equiv.sum_comp finProdFinEquiv.symm
    (fun jk : Fin t × Fin d => rowBase r d B + selectedWeight S jk.1 *
      (8 * magnitudeWidth B + 2)), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [Nat.mul_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- An explicit finite sum, avoiding division in the exact multiplication cost. -/
def multiplyGates (m n : Nat) : Nat :=
  ∑ i : Fin n, (2 * m + 19 * (m + (i.val + 1)))

theorem multiply_gates_exact (m n : Nat) :
    (Circuit.multiply m n).gates = multiplyGates m n := by
  induction n with
  | zero => simp [Circuit.multiply, multiplyGates]
  | succ n ih =>
    simp only [Circuit.multiply, Circuit.gates_comp, Circuit.gates_fanout,
      Circuit.gates_partialProduct, Circuit.gates_shiftOutput, Circuit.gates_relabel,
      Circuit.gates_select, Circuit.gates_mapOutput, Circuit.gates_adder, ih]
    simp only [multiplyGates, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    omega

/-- Twice the multiplier count is an ordinary polynomial in its two widths. -/
theorem multiplyGates_twice (m n : Nat) :
    2 * multiplyGates m n = 42 * m * n + 19 * n * (n + 1) := by
  induction n with
  | zero => simp [multiplyGates]
  | succ n ih =>
    have hs : multiplyGates m (n + 1) = multiplyGates m n +
        (2 * m + 19 * (m + (n + 1))) := by
      simp only [multiplyGates, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [hs, Nat.mul_add, ih]
    ring

/-- Squaring adds two generated zero pins to the exact schoolbook multiplier. -/
theorem squareCircuit_gates_exact {r d : Nat} (B : Nat) (i : Fin r) (k : Fin d) :
    (SourceCircuit.squareCircuit B i k).gates =
      multiplyGates (magnitudeWidth B) (magnitudeWidth B) + 2 := by
  simp [SourceCircuit.squareCircuit, multiply_gates_exact]
  omega

def normGates (r d B : Nat) : Nat :=
  r * d * (multiplyGates (magnitudeWidth B) (magnitudeWidth B) + 3 +
    19 * SourceCircuit.workWidth r d B) + 2 + 20 * SourceCircuit.workWidth r d B

/-- The threshold changes constant selectors but cannot change the norm count. -/
theorem normCircuit_gates_exact (r d B F : Nat) :
    (SourceCircuit.normCircuit (r := r) (d := d) B F).gates = normGates r d B := by
  simp [SourceCircuit.normCircuit, SourceCircuit.normSumCircuit,
    SourceCircuit.normSummands, squareCircuit_gates_exact, normGates]
  ring

/-- The original unmasked source circuit, before public-capacity padding. -/
def sourceGates {r t : Nat} (d B : Nat) (a : SourcePaddingCircuit.Instance r t) : Nat :=
  r * d * (40 * magnitudeWidth B + 7) + t * d * (rowBase r d B + 2) +
    d * (∑ j, rowWeight a j) * (8 * magnitudeWidth B + 2) + normGates r d B + 4

theorem circuit_matrix_gates_exact {r d t : Nat} (B F : Nat)
    (a : SourcePaddingCircuit.Instance r t) :
    (SourceCircuit.circuit (d := d) B F (SourcePaddingCircuit.matrix a)).gates =
      sourceGates d B a := by
  simp only [SourceCircuit.circuit, Circuit.gates_comp, Circuit.gates_fanout,
    Circuit.gates_and, SourceCircuit.canonicalCircuit_gates, rowsCircuit_gates_exact,
    selectedWeight_matrix, normCircuit_gates_exact]
  unfold sourceGates
  omega

/-- Exact mask count, named in terms of the descriptor's Hamming weight. -/
theorem maskCircuit_gates_exact {n : Nat} (eta : BinaryWord n) :
    (SourcePaddingCircuit.maskCircuit eta).gates = wordWeight eta :=
  SourcePaddingCircuit.maskCircuit_gates eta

/-- A point equality uses one inverter for each zero target bit. -/
theorem pointBit_gates_exact {n : Nat} (p : BinaryWord n) (i : Fin n) :
    (SourcePaddingCircuit.pointBit p i).gates =
      if bitToBool (p i) then 0 else 1 := by
  cases h : bitToBool (p i) <;> simp [SourcePaddingCircuit.pointBit, h]

/-- Point costs are data dependent even at fixed raw-input length. -/
theorem pointCircuit_gates_exact {n : Nat} (p : BinaryWord n) :
    (SourcePaddingCircuit.pointCircuit p).gates =
      (∑ i, if bitToBool (p i) then 0 else 1) + 2 * n := by
  simp [SourcePaddingCircuit.pointCircuit, pointBit_gates_exact]

/-- The addition form avoids natural subtraction when relating point weight. -/
theorem pointCircuit_gates_add_weight {n : Nat} (p : BinaryWord n) :
    (SourcePaddingCircuit.pointCircuit p).gates + wordWeight p = 3 * n := by
  have hw : (∑ i, if bitToBool (p i) then 0 else 1) + wordWeight p = n := by
    unfold wordWeight
    rw [← Finset.sum_add_distrib]
    have hs : (∑ i : Fin n, ((if bitToBool (p i) then 0 else 1) +
        (if bitToBool (p i) then 1 else 0))) = ∑ _i : Fin n, 1 := by
      apply Finset.sum_congr rfl
      intro i _
      cases bitToBool (p i) <;> rfl
    simpa using hs
  rw [pointCircuit_gates_exact]
  omega

/-- Exact full source-branch cost; the affine matrix and offset do not appear. -/
def maskedSourceGates {r t : Nat} (d B : Nat)
    (a : SourcePaddingCircuit.Instance r t)
    (h : IsolationOutcome (SourceEncoding.bitLength r d B))
    (eta : BinaryWord (SourceEncoding.bitLength r d B)) : Nat :=
  wordWeight eta + sourceGates d B a +
    isolationMenuIndex h.1 * (4 * SourceEncoding.bitLength r d B + 3) + 2

theorem sourceCircuit_gates_exact {r d t : Nat} (B F : Nat)
    (a : SourcePaddingCircuit.Instance r t)
    (h : IsolationOutcome (SourceEncoding.bitLength r d B))
    (eta : BinaryWord (SourceEncoding.bitLength r d B)) :
    (SourcePaddingCircuit.sourceCircuit (d := d) B F a h eta).gates =
      maskedSourceGates d B a h eta := by
  simp only [SourcePaddingCircuit.sourceCircuit, Circuit.gates_comp,
    Circuit.gates_fanout, Circuit.gates_and, maskCircuit_gates_exact,
    circuit_matrix_gates_exact, SourcePaddingCircuit.hashCircuit_gates]
  unfold maskedSourceGates
  omega

/-- Weight of a source-row prefix, used to place the next variable-length block. -/
def rowPrefixWeight {r t : Nat} (a : SourcePaddingCircuit.Instance r t)
    (j : Fin t) (q : Nat) (hq : q ≤ r) : Nat :=
  ∑ i : Fin q, if a j (Fin.castLE hq i) then 1 else 0

/-- Weight of a descriptor prefix, used for point and mask block offsets. -/
def wordPrefixWeight {n : Nat} (u : BinaryWord n) (q : Nat) (hq : q ≤ n) : Nat :=
  ∑ i : Fin q, if bitToBool (u (Fin.castLE hq i)) then 1 else 0

@[simp] theorem rowPrefixWeight_full {r t : Nat}
    (a : SourcePaddingCircuit.Instance r t) (j : Fin t) :
    rowPrefixWeight a j r (le_refl r) = rowWeight a j := by
  rfl

@[simp] theorem wordPrefixWeight_full {n : Nat} (u : BinaryWord n) :
    wordPrefixWeight u n (le_refl n) = wordWeight u := by
  rfl

/-- Exact accumulated length of a prefix of original source row-term blocks. -/
theorem rowTerm_prefix_gates {r d t : Nat} (B : Nat)
    (a : SourcePaddingCircuit.Instance r t) (j : Fin t) (k : Fin d)
    (negative : Bool) (q : Nat) (hq : q ≤ r) :
    (∑ i : Fin q, (SourceCircuit.rowTerm B (SourcePaddingCircuit.matrix a)
      j k negative (Fin.castLE hq i)).gates) =
        q + rowPrefixWeight a j q hq * rowTermIncrement B negative := by
  simp only [rowTerm_gates_exact, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  congr 1
  unfold rowPrefixWeight
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  cases h : a j (Fin.castLE hq i) <;> simp [SourcePaddingCircuit.matrix, h]

/-- Every selected row term is followed by a fixed-width accumulator adder. -/
theorem rowAccumulator_prefix_gates {r d t : Nat} (B : Nat)
    (a : SourcePaddingCircuit.Instance r t) (j : Fin t) (k : Fin d)
    (negative : Bool) (q : Nat) (hq : q ≤ r) :
    (Circuit.sumWords (SourceCircuit.one r d B)
      (fun i : Fin q => SourceCircuit.rowTerm B (SourcePaddingCircuit.matrix a)
        j k negative (Fin.castLE hq i))).gates =
      q + rowPrefixWeight a j q hq * rowTermIncrement B negative + 1 +
        q * (1 + 19 * SourceCircuit.workWidth r d B) := by
  rw [Circuit.gates_sumWords, rowTerm_prefix_gates]

/-- Prefix mask lengths are Hamming weights of exactly the preceding bits. -/
theorem mask_prefix_gates {n : Nat} (eta : BinaryWord n) (q : Nat) (hq : q ≤ n) :
    (Circuit.bundle (fun i : Fin q =>
      SourcePaddingCircuit.maskBit eta (Fin.castLE hq i))).gates =
        wordPrefixWeight eta q hq := by
  rw [Circuit.gates_bundle]
  apply Finset.sum_congr rfl
  intro i _
  cases h : bitToBool (eta (Fin.castLE hq i)) <;>
    simp [SourcePaddingCircuit.maskBit, h]

/-- Prefix point offsets include two conjunction gates for every target bit. -/
theorem point_prefix_gates_add_weight {n : Nat} (p : BinaryWord n)
    (q : Nat) (hq : q ≤ n) :
    (Circuit.all (SourcePaddingCircuit.one n)
      (fun i : Fin q => SourcePaddingCircuit.pointBit p (Fin.castLE hq i))).gates +
        wordPrefixWeight p q hq = 3 * q := by
  have hs : (∑ i : Fin q, (SourcePaddingCircuit.pointBit p (Fin.castLE hq i)).gates) +
      wordPrefixWeight p q hq = q := by
    simp only [pointBit_gates_exact, wordPrefixWeight, ← Finset.sum_add_distrib]
    have he : (∑ i : Fin q, ((if bitToBool (p (Fin.castLE hq i)) then 0 else 1) +
        (if bitToBool (p (Fin.castLE hq i)) then 1 else 0))) = ∑ _i : Fin q, 1 := by
      apply Finset.sum_congr rfl
      intro i _
      cases bitToBool (p (Fin.castLE hq i)) <;> rfl
    simpa using he
  rw [Circuit.gates_all]
  omega

/-- The ordinary subtraction form computes the next point block's gate offset. -/
theorem point_prefix_gates {n : Nat} (p : BinaryWord n) (q : Nat) (hq : q ≤ n) :
    (Circuit.all (SourcePaddingCircuit.one n)
      (fun i : Fin q => SourcePaddingCircuit.pointBit p (Fin.castLE hq i))).gates =
        3 * q - wordPrefixWeight p q hq := by
  have h := point_prefix_gates_add_weight p q hq
  omega

theorem wordWeight_le {n : Nat} (u : BinaryWord n) : wordWeight u ≤ n := by
  unfold wordWeight
  calc
    _ ≤ ∑ _i : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro i _
      cases bitToBool (u i) <;> decide
    _ = n := by simp

theorem rowWeight_le {r t : Nat} (a : SourcePaddingCircuit.Instance r t)
    (j : Fin t) : rowWeight a j ≤ r := by
  unfold rowWeight
  calc
    _ ≤ ∑ _i : Fin r, 1 := by
      apply Finset.sum_le_sum
      intro i _
      cases a j i <;> decide
    _ = r := by simp

/-- The chosen prefix changes the hash count; tape entries and offsets do not. -/
theorem hashCircuit_gates_eq_of_menu {n : Nat} (h h' : IsolationOutcome n)
    (hm : isolationMenuIndex h.1 = isolationMenuIndex h'.1) :
    (SourcePaddingCircuit.hashCircuit h).gates =
      (SourcePaddingCircuit.hashCircuit h').gates := by
  rw [SourcePaddingCircuit.hashCircuit_gates, SourcePaddingCircuit.hashCircuit_gates, hm]

/-- Equal descriptor statistics suffice for equal lengths, not equal wiring. -/
theorem sourceCircuit_gates_eq_of_statistics {r d t : Nat} (B F F' : Nat)
    (a a' : SourcePaddingCircuit.Instance r t)
    (h h' : IsolationOutcome (SourceEncoding.bitLength r d B))
    (eta eta' : BinaryWord (SourceEncoding.bitLength r d B))
    (ha : (∑ j, rowWeight a j) = ∑ j, rowWeight a' j)
    (hh : isolationMenuIndex h.1 = isolationMenuIndex h'.1)
    (he : wordWeight eta = wordWeight eta') :
    (SourcePaddingCircuit.sourceCircuit (d := d) B F a h eta).gates =
      (SourcePaddingCircuit.sourceCircuit (d := d) B F' a' h' eta').gates := by
  rw [sourceCircuit_gates_exact, sourceCircuit_gates_exact]
  simp only [maskedSourceGates, sourceGates, ha, hh, he]

/-- The exact data-dependent source length remains under the public capacity. -/
theorem maskedSourceGates_le_capacity {r d t : Nat} (B : Nat)
    (a : SourcePaddingCircuit.Instance r t)
    (h : IsolationOutcome (SourceEncoding.bitLength r d B))
    (eta : BinaryWord (SourceEncoding.bitLength r d B)) :
    maskedSourceGates d B a h eta ≤ SourcePaddingCircuit.capacity r d t B := by
  rw [← sourceCircuit_gates_exact B 0 a h eta]
  exact SourcePaddingCircuit.sourceCircuit_gates_le B 0 a h eta

/-- Exact number of appended padding gates in the source branch. -/
theorem source_padding_gates {r d t : Nat} (B F : Nat)
    (a : SourcePaddingCircuit.Instance r t)
    (h : IsolationOutcome (SourceEncoding.bitLength r d B))
    (eta : BinaryWord (SourceEncoding.bitLength r d B)) :
    SourcePaddingCircuit.capacity r d t B -
      (SourcePaddingCircuit.sourceCircuit (d := d) B F a h eta).gates =
        SourcePaddingCircuit.capacity r d t B - maskedSourceGates d B a h eta := by
  rw [sourceCircuit_gates_exact]

/-- Original gates plus exact unused padding recover the common public capacity. -/
theorem source_gates_add_padding {r d t : Nat} (B : Nat)
    (a : SourcePaddingCircuit.Instance r t)
    (h : IsolationOutcome (SourceEncoding.bitLength r d B))
    (eta : BinaryWord (SourceEncoding.bitLength r d B)) :
    maskedSourceGates d B a h eta +
      (SourcePaddingCircuit.capacity r d t B - maskedSourceGates d B a h eta) =
        SourcePaddingCircuit.capacity r d t B := by
  exact Nat.add_sub_of_le (maskedSourceGates_le_capacity B a h eta)

end NuSeal.SourceProgramSerializationTopology
