import Theoretical.Source.SourcePromise

/-!
# Actual upward padding of the original promise

Independent block copies are followed by zero columns and repetitions of an
existing row. In particular no right-hand-side-one zero row is introduced.
The constructions are explicit functions on finite index types.
-/
namespace NuSeal.SourcePromise
open scoped BigOperators

def repeatedMatrix {r t : Nat} (S : Fin t → Fin r → Int) (a : Nat) :
    Fin (a * t) → Fin (a * r) → Int := fun j i =>
  if (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm i).1 then
    S (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm i).2 else 0

def blockVector {r a : Nat} (y : Fin (a * r) → Int) (b : Fin a) : Fin r → Int :=
  fun i => y (finProdFinEquiv (b, i))

def repeatedVector {r : Nat} (c : Fin r → Int) (a : Nat) : Fin (a * r) → Int :=
  fun i => c (finProdFinEquiv.symm i).2

@[simp] theorem block_repeatedVector {r a : Nat} (c : Fin r → Int) (b : Fin a) :
    blockVector (repeatedVector c a) b = c := by
  funext i
  simp [blockVector, repeatedVector]

theorem repeated_row {r t a : Nat} (S : Fin t → Fin r → Int)
    (y : Fin (a * r) → Int) (b : Fin a) (j : Fin t) :
    rowEval (repeatedMatrix S a) y (finProdFinEquiv (b, j)) =
      rowEval S (blockVector y b) j := by
  unfold rowEval repeatedMatrix
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin a × Fin r ≃ Fin (a * r))]
  simp [Fintype.sum_prod_type, blockVector]

theorem repeated_norm {r a : Nat} (y : Fin (a * r) → Int) :
    coeffNormSq y = ∑ b : Fin a, coeffNormSq (blockVector y b) := by
  unfold coeffNormSq
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin a × Fin r ≃ Fin (a * r))]
  simp [Fintype.sum_prod_type, blockVector]

theorem repeatedVector_norm {r : Nat} (c : Fin r → Int) (a : Nat) :
    coeffNormSq (repeatedVector c a) = a * coeffNormSq c := by
  rw [repeated_norm]
  simp

theorem repeated_binary {r t : Nat} (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) (a : Nat) : BinaryMatrix (repeatedMatrix S a) := by
  intro j i
  unfold repeatedMatrix
  split
  · exact hS _ _
  · exact Or.inl rfl

theorem repeated_yes (N a : Nat) {r t : Nat} (S : Fin t → Fin r → Int)
    (h16 : 16 ∣ N) (hyes : Yes N S) : Yes (a * N) (repeatedMatrix S a) := by
  obtain ⟨c, hbin, hrows, hnorm⟩ := hyes
  refine ⟨repeatedVector c a, fun i => hbin _, ?_, ?_⟩
  · intro j
    obtain ⟨bj, rfl⟩ := finProdFinEquiv.surjective j
    rw [repeated_row, block_repeatedVector]
    exact hrows _
  · rw [repeatedVector_norm, hnorm, Nat.mul_div_assoc _ h16]
    push_cast
    rfl

theorem repeated_no (N a : Nat) {r t : Nat} (S : Fin t → Fin r → Int)
    (hno : No N S) : No (a * N) (repeatedMatrix S a) := by
  intro y hy
  rw [repeated_norm]
  have hb : ∀ b : Fin a, (N : Int) ≤ coeffNormSq (blockVector y b) := by
    intro b
    apply hno
    intro j
    rw [← repeated_row]
    exact hy _
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hb b)
  simpa using hs

/-- Append only zero columns, with no change to the row constraints. -/
def zeroColumns {r t : Nat} (S : Fin t → Fin r → Int) (z : Nat) :
    Fin t → Fin (r + z) → Int := fun j => Fin.append (S j) (fun _ => 0)

def zeroExtend {r : Nat} (c : Fin r → Int) (z : Nat) : Fin (r + z) → Int :=
  Fin.append c (fun _ => 0)

theorem zeroColumns_row {r t z : Nat} (S : Fin t → Fin r → Int)
    (y : Fin (r + z) → Int) (j : Fin t) :
    rowEval (zeroColumns S z) y j = rowEval S (fun i => y (Fin.castAdd z i)) j := by
  simp [rowEval, zeroColumns, Fin.sum_univ_add]

theorem prefix_norm_le {r z : Nat} (y : Fin (r + z) → Int) :
    coeffNormSq (fun i : Fin r => y (Fin.castAdd z i)) ≤ coeffNormSq y := by
  unfold coeffNormSq
  rw [Fin.sum_univ_add]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

@[simp] theorem zeroExtend_norm {r : Nat} (c : Fin r → Int) (z : Nat) :
    coeffNormSq (zeroExtend c z) = coeffNormSq c := by
  simp [coeffNormSq, zeroExtend, Fin.sum_univ_add]

theorem zeroColumns_binary {r t : Nat} (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) (z : Nat) : BinaryMatrix (zeroColumns S z) := by
  intro j i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa [zeroColumns] using hS j i
  · simp [zeroColumns]

theorem zeroColumns_yes (N z : Nat) {r t : Nat} (S : Fin t → Fin r → Int)
    (hyes : Yes N S) : Yes N (zeroColumns S z) := by
  obtain ⟨c, hbin, hrows, hnorm⟩ := hyes
  refine ⟨zeroExtend c z, ?_, ?_, by simpa using hnorm⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [zeroExtend] using hbin i
    · simp [zeroExtend]
  · intro j
    rw [zeroColumns_row]
    simpa [zeroExtend] using hrows j

theorem zeroColumns_no (N z : Nat) {r t : Nat} (S : Fin t → Fin r → Int)
    (hno : No N S) : No N (zeroColumns S z) := by
  intro y hy
  apply le_trans (hno (fun i => y (Fin.castAdd z i)) ?_) (prefix_norm_le y)
  intro j
  rw [← zeroColumns_row]
  exact hy j

/-- Repeat the first existing row; this operation requires a nonempty matrix. -/
def duplicateRows {r t : Nat} (S : Fin t → Fin r → Int) (w : Nat) (ht : 0 < t) :
    Fin (t + w) → Fin r → Int := Fin.append S (fun _ => S ⟨0, ht⟩)

theorem duplicateRows_binary {r t : Nat} (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) (w : Nat) (ht : 0 < t) :
    BinaryMatrix (duplicateRows S w ht) := by
  intro j i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [duplicateRows] using hS j i
  · simpa [duplicateRows] using hS ⟨0, ht⟩ i

theorem duplicateRows_rows_iff {r t w : Nat} (S : Fin t → Fin r → Int)
    (ht : 0 < t) (y : Fin r → Int) :
    (∀ j, rowEval (duplicateRows S w ht) y j = 1) ↔
      ∀ j, rowEval S y j = 1 := by
  constructor
  · intro h j
    simpa [rowEval, duplicateRows] using h (Fin.castAdd w j)
  · intro h j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [rowEval, duplicateRows] using h j
    · simpa [rowEval, duplicateRows] using h ⟨0, ht⟩

theorem duplicateRows_yes (N w : Nat) {r t : Nat} (S : Fin t → Fin r → Int)
    (ht : 0 < t) (hyes : Yes N S) : Yes N (duplicateRows S w ht) := by
  obtain ⟨c, hbin, hrows, hnorm⟩ := hyes
  exact ⟨c, hbin, (duplicateRows_rows_iff S ht c).mpr hrows, hnorm⟩

theorem duplicateRows_no (N w : Nat) {r t : Nat} (S : Fin t → Fin r → Int)
    (ht : 0 < t) (hno : No N S) : No N (duplicateRows S w ht) := by
  intro c hc
  exact hno c ((duplicateRows_rows_iff S ht c).mp hc)

/-- Dimension transport only; this adds no equations or columns. -/
def castMatrix {r t R T : Nat} (S : Fin t → Fin r → Int) (hr : r = R) (ht : t = T) :
    Fin T → Fin R → Int := fun j i => S (Fin.cast ht.symm j) (Fin.cast hr.symm i)

theorem castMatrix_binary {r t R T : Nat} (S : Fin t → Fin r → Int)
    (hr : r = R) (ht : t = T) (hS : BinaryMatrix S) :
    BinaryMatrix (castMatrix S hr ht) := fun _j _i => hS _ _

theorem castMatrix_yes (N : Nat) {r t R T : Nat} (S : Fin t → Fin r → Int)
    (hr : r = R) (ht : t = T) (hyes : Yes N S) : Yes N (castMatrix S hr ht) := by
  subst R
  subst T
  exact hyes

theorem castMatrix_no (N : Nat) {r t R T : Nat} (S : Fin t → Fin r → Int)
    (hr : r = R) (ht : t = T) (hno : No N S) : No N (castMatrix S hr ht) := by
  subst R
  subst T
  exact hno

/-- Legal original indices are powers of two with exponent at least four. -/
def LegalIndex (N : Nat) : Prop := ∃ e : Nat, 4 ≤ e ∧ N = 2 ^ e

theorem legalIndex_ge_sixteen (N : Nat) (hN : LegalIndex N) : 16 ≤ N := by
  obtain ⟨e, he, rfl⟩ := hN
  change 2 ^ 4 ≤ 2 ^ e
  exact Nat.pow_le_pow_right (by decide : 0 < 2) he

theorem legalIndex_divisible_sixteen (N : Nat) (hN : LegalIndex N) : 16 ∣ N := by
  obtain ⟨e, he, rfl⟩ := hN
  exact Nat.pow_dvd_pow 2 he

theorem legalIndex_dvd_of_le (N M : Nat) (hN : LegalIndex N) (hM : LegalIndex M)
    (hNM : N ≤ M) : N ∣ M := by
  obtain ⟨e, _, rfl⟩ := hN
  obtain ⟨f, _, rfl⟩ := hM
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hNM)

theorem upward_block_dimension (N M : Nat) (hN : 0 < N) (hNM : N ≤ M)
    (hdvd : N ∣ M) :
    0 < M / N * N ^ 2 ∧ M / N * N ^ 2 ≤ M ^ 2 := by
  have ha : 0 < M / N := Nat.div_pos hNM hN
  have heq : M / N * N = M := Nat.div_mul_cancel hdvd
  constructor
  · exact Nat.mul_pos ha (Nat.pow_pos hN)
  · calc
      M / N * N ^ 2 = M * N := by rw [pow_two, ← Nat.mul_assoc, heq]
      _ ≤ M * M := Nat.mul_le_mul_left M hNM
      _ = M ^ 2 := (pow_two M).symm

/-- M/N independent original blocks, zero columns, and duplicated existing rows,
with its actual final dimension M² × M². -/
def upwardMatrix (N M : Nat) (hN : 0 < N) (hNM : N ≤ M) (hdvd : N ∣ M)
    (S : Fin (N ^ 2) → Fin (N ^ 2) → Int) : Fin (M ^ 2) → Fin (M ^ 2) → Int :=
  let a := M / N
  let z := M ^ 2 - a * N ^ 2
  let hd := upward_block_dimension N M hN hNM hdvd
  let hdim : a * N ^ 2 + z = M ^ 2 := Nat.add_sub_of_le hd.2
  castMatrix (duplicateRows (zeroColumns (repeatedMatrix S a) z) z hd.1) hdim hdim

theorem upwardMatrix_binary (N M : Nat) (hN : 0 < N) (hNM : N ≤ M) (hdvd : N ∣ M)
    (S : Fin (N ^ 2) → Fin (N ^ 2) → Int) (hS : BinaryMatrix S) :
    BinaryMatrix (upwardMatrix N M hN hNM hdvd S) := by
  unfold upwardMatrix
  apply castMatrix_binary
  apply duplicateRows_binary
  apply zeroColumns_binary
  exact repeated_binary S hS _

theorem upwardMatrix_yes (N M : Nat) (hN : 0 < N) (hNM : N ≤ M) (hdvd : N ∣ M)
    (h16 : 16 ∣ N) (S : Fin (N ^ 2) → Fin (N ^ 2) → Int) (hyes : Yes N S) :
    Yes M (upwardMatrix N M hN hNM hdvd S) := by
  unfold upwardMatrix
  apply castMatrix_yes
  apply duplicateRows_yes
  apply zeroColumns_yes
  have h := repeated_yes N (M / N) S h16 hyes
  simpa only [Nat.div_mul_cancel hdvd] using h

theorem upwardMatrix_no (N M : Nat) (hN : 0 < N) (hNM : N ≤ M) (hdvd : N ∣ M)
    (S : Fin (N ^ 2) → Fin (N ^ 2) → Int) (hno : No N S) :
    No M (upwardMatrix N M hN hNM hdvd S) := by
  unfold upwardMatrix
  apply castMatrix_no
  apply duplicateRows_no
  apply zeroColumns_no
  have h := repeated_no N (M / N) S hno
  simpa only [Nat.div_mul_cancel hdvd] using h

/-- End-to-end upward padding at legal dyadic indices, followed by the unchanged
original B₀(M), F₀(M), q₀(M) source checks at the new index. -/
theorem dyadic_upward_preserves_checks (N M : Nat) (hN : LegalIndex N)
    (hM : LegalIndex M) (hNM : N ≤ M)
    (S : Fin (N ^ 2) → Fin (N ^ 2) → Int) (hS : BinaryMatrix S) :
    let hNpos : 0 < N := lt_of_lt_of_le (by decide : 0 < 16) (legalIndex_ge_sixteen N hN)
    let S' := upwardMatrix N M hNpos hNM (legalIndex_dvd_of_le N M hN hM hNM) S
    let p := generatedSourceParameters M (legalIndex_ge_sixteen M hM)
    (Yes N S → ∃ u : BinaryWord (SourceEncoding.bitLength (M ^ 2) 256 p.radius),
      SourceEncoding.sourceVerifier p.radius p.scale S' u = true) ∧
    (No N S → ∀ y : Fin (M ^ 2) → Fin 256 → Int,
      finalSourceCheck (z := p.width - 2 * M ^ 2) p S' y = false) := by
  dsimp only
  constructor
  · intro hyes
    apply generated_yes_sourceVerifier M (legalIndex_ge_sixteen M hM) (by decide)
    exact upwardMatrix_yes N M _ hNM _ (legalIndex_divisible_sixteen N hN) S hyes
  · intro hno y
    apply generated_no_finalSourceCheck M (legalIndex_ge_sixteen M hM) (by decide)
    · exact upwardMatrix_no N M _ hNM _ S hno
    · omega
    · exact upwardMatrix_binary N M _ hNM _ S hS

end NuSeal.SourcePromise
