import Theoretical.Source.SourcePromiseRank
import Theoretical.Probability.IsolationMenu

/-!
# Combinatorial exact-cover normalization

The published gap-hardness theorem itself is deliberately not postulated here.
`CoverGapNo` is its combinatorial NO interface. The lemmas below prove why a
signed integer solution has a covering support, how forced singleton sets
change the norm, and the concrete normalization and dimension estimates.
-/
namespace NuSeal.SourcePromise
open scoped BigOperators

/-- A set of columns covers all elements of the incidence matrix. -/
def Covers {J M : Nat} (S : Fin M → Fin J → Int) (U : Finset (Fin J)) : Prop :=
  ∀ j, ∃ i ∈ U, S j i = 1

/-- Only the finite combinatorial gap, not an NP-hardness assumption. -/
def CoverGapNo {J M : Nat} (S : Fin M → Fin J → Int) (K : Nat) : Prop :=
  ∀ U : Finset (Fin J), Covers S U → 32 * K ≤ U.card

def nonzeroSupport {J : Nat} (c : Fin J → Int) : Finset (Fin J) :=
  Finset.univ.filter (fun i => c i ≠ 0)

theorem integer_solution_support_covers {J M : Nat} (S : Fin M → Fin J → Int)
    (hS : BinaryMatrix S) (c : Fin J → Int) (hc : ∀ j, rowEval S c j = 1) :
    Covers S (nonzeroSupport c) := by
  intro j
  by_contra hn
  have hall : ∀ i, S j i * c i = 0 := by
    intro i
    by_cases hz : c i = 0
    · simp [hz]
    · have hmem : i ∈ nonzeroSupport c := by simp [nonzeroSupport, hz]
      have hnot : S j i ≠ 1 := fun ho => hn ⟨i, hmem, ho⟩
      rcases hS j i with h0 | h1
      · simp [h0]
      · exact False.elim (hnot h1)
  have hzero : rowEval S c j = 0 := by simp [rowEval, hall]
  have hone := hc j
  omega

theorem support_card_le_norm {J : Nat} (c : Fin J → Int) :
    ((nonzeroSupport c).card : Int) ≤ coeffNormSq c := by
  calc
    ((nonzeroSupport c).card : Int) = ∑ i ∈ nonzeroSupport c, (1 : Int) := by simp
    _ ≤ ∑ i ∈ nonzeroSupport c, c i ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hn : c i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hp := sq_pos_of_ne_zero hn
      omega
    _ ≤ ∑ i : Fin J, c i ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro i _ _
      exact sq_nonneg _
    _ = coeffNormSq c := rfl

theorem coverGapNo_integer_no {J M : Nat} (S : Fin M → Fin J → Int)
    (hS : BinaryMatrix S) (K : Nat) (hgap : CoverGapNo S K) : No (32 * K) S := by
  intro c hc
  have h := hgap (nonzeroSupport c) (integer_solution_support_covers S hS c hc)
  exact le_trans (by exact_mod_cast h) (support_card_le_norm c)

/-- Add d fresh elements, each in one new singleton set and no original set. -/
def forcedSingletons {J M : Nat} (S : Fin M → Fin J → Int) (d : Nat) :
    Fin (M + d) → Fin (J + d) → Int :=
  Fin.append (zeroColumns S d)
    (fun j => Fin.append (fun _ => 0) (fun i => if i = j then 1 else 0))

theorem forcedSingletons_old_row {J M d : Nat} (S : Fin M → Fin J → Int)
    (y : Fin (J + d) → Int) (j : Fin M) :
    rowEval (forcedSingletons S d) y (Fin.castAdd d j) =
      rowEval S (fun i => y (Fin.castAdd d i)) j := by
  simp [rowEval, forcedSingletons, zeroColumns, Fin.sum_univ_add]

theorem forcedSingletons_new_row {J M d : Nat} (S : Fin M → Fin J → Int)
    (y : Fin (J + d) → Int) (j : Fin d) :
    rowEval (forcedSingletons S d) y (Fin.natAdd M j) = y (Fin.natAdd J j) := by
  simp [rowEval, forcedSingletons, Fin.sum_univ_add]

theorem forcedSingletons_binary {J M : Nat} (S : Fin M → Fin J → Int)
    (hS : BinaryMatrix S) (d : Nat) : BinaryMatrix (forcedSingletons S d) := by
  intro j i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [forcedSingletons] using zeroColumns_binary S hS d j i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [forcedSingletons]
    · simp only [forcedSingletons, Fin.append_right]
      split <;> simp

theorem forcedSingletons_yes (K d : Nat) {J M : Nat} (S : Fin M → Fin J → Int)
    (hyes : Yes (16 * K) S) : Yes (16 * (K + d)) (forcedSingletons S d) := by
  obtain ⟨c, hbin, hrows, hnorm⟩ := hyes
  refine ⟨Fin.append c (fun _ => 1), ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hbin i
    · simp
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [forcedSingletons_old_row]
      simpa using hrows j
    · simp [forcedSingletons_new_row]
  · simp only [coeffNormSq, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    simpa [Nat.mul_div_right, coeffNormSq] using congrArg (fun z : Int => z + d) hnorm

theorem forcedSingletons_no (L d : Nat) {J M : Nat} (S : Fin M → Fin J → Int)
    (hno : No L S) : No (L + d) (forcedSingletons S d) := by
  intro y hy
  have hrows : ∀ j, rowEval S (fun i => y (Fin.castAdd d i)) j = 1 := by
    intro j
    rw [← forcedSingletons_old_row]
    exact hy _
  have hnew : ∀ i : Fin d, y (Fin.natAdd J i) = 1 := by
    intro i
    rw [← forcedSingletons_new_row S y i]
    exact hy _
  have hnorm := hno _ hrows
  simpa [coeffNormSq, Fin.sum_univ_add, hnew] using
    add_le_add_right hnorm (d : Int)

/-- Rectangular-to-square padding using only zero columns and existing rows. -/
def squarePadding {J M : Nat} (S : Fin M → Fin J → Int) (R : Nat)
    (hM : 0 < M) (hMR : M ≤ R) (hJR : J ≤ R) : Fin R → Fin R → Int :=
  castMatrix (duplicateRows (zeroColumns S (R - J)) (R - M) hM)
    (Nat.add_sub_of_le hJR) (Nat.add_sub_of_le hMR)

theorem squarePadding_binary {J M : Nat} (S : Fin M → Fin J → Int) (hS : BinaryMatrix S)
    (R : Nat) (hM : 0 < M) (hMR : M ≤ R) (hJR : J ≤ R) :
    BinaryMatrix (squarePadding S R hM hMR hJR) := by
  unfold squarePadding
  exact castMatrix_binary _ _ _ (duplicateRows_binary _ (zeroColumns_binary S hS _) _ _)

theorem squarePadding_yes (N : Nat) {J M : Nat} (S : Fin M → Fin J → Int)
    (R : Nat) (hM : 0 < M) (hMR : M ≤ R) (hJR : J ≤ R) (hyes : Yes N S) :
    Yes N (squarePadding S R hM hMR hJR) := by
  unfold squarePadding
  exact castMatrix_yes N _ _ _ (duplicateRows_yes N _ _ _ (zeroColumns_yes N _ S hyes))

theorem squarePadding_no (N : Nat) {J M : Nat} (S : Fin M → Fin J → Int)
    (R : Nat) (hM : 0 < M) (hMR : M ≤ R) (hJR : J ≤ R) (hno : No N S) :
    No N (squarePadding S R hM hMR hJR) := by
  unfold squarePadding
  exact castMatrix_no N _ _ _ (duplicateRows_no N _ _ _ (zeroColumns_no N _ S hno))

theorem squarePadding_rank_le {J M : Nat} (S : Fin M → Fin J → Int)
    (R : Nat) (hM : 0 < M) (hMR : M ≤ R) (hJR : J ≤ R) :
    rationalRank (squarePadding S R hM hMR hJR) ≤ M := by
  unfold squarePadding
  rw [castMatrix_rank]
  exact (duplicateRows_rank_le _ _ _).trans
    ((zeroColumns_rank_le _ _).trans (Matrix.rank_le_height (rationalMatrix S)))

def normalizationCopies (M J : Nat) : Nat := M + J + 1

def normalizationWeight (M J K : Nat) : Nat := normalizationCopies M J * K

def normalizationIndex (M J K : Nat) : Nat := nextPowerOfTwo (16 * normalizationWeight M J K)

def normalizationSingletons (M J K : Nat) : Nat :=
  normalizationIndex M J K / 16 - normalizationWeight M J K

/-- Exact arithmetic of the original t, k, nextpow2, and forced-singleton rule. -/
theorem normalization_arithmetic (M J K : Nat) (hK : 0 < K) :
    let t := normalizationCopies M J
    let k := normalizationWeight M J K
    let N := normalizationIndex M J K
    let d := normalizationSingletons M J K
    LegalIndex N ∧ k + d = N / 16 ∧ N < 32 * k + d ∧
      t * M + d ≤ k ^ 2 - 1 ∧ t * J + d ≤ k ^ 2 - 1 ∧
      128 * (k ^ 2 - 1) ≤ N ^ 2 := by
  let t := normalizationCopies M J
  let k := normalizationWeight M J K
  let N := normalizationIndex M J K
  let d := normalizationSingletons M J K
  have ht : 0 < t := by dsimp [t, normalizationCopies]; omega
  have htk : t ≤ k := by
    change t ≤ t * K
    nlinarith
  have hk : 0 < k := lt_of_lt_of_le ht htk
  have hlo : 16 * k ≤ N := le_nextPowerOfTwo _
  have hhi : N < 32 * k := by
    have h := pow_clog_lt_twice (16 * k) (by omega)
    change 2 ^ Nat.clog 2 (16 * k) < 32 * k
    omega
  have hlegal : LegalIndex N := by
    refine ⟨Nat.clog 2 (16 * k), ?_, rfl⟩
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    change 16 ≤ N
    omega
  have hkplus : k ≤ N / 16 := by omega
  have hd : k + d = N / 16 := Nat.add_sub_of_le hkplus
  have hdk : d < k := by change N / 16 - k < k; omega
  have htm : M ≤ t - 1 := by dsimp [t, normalizationCopies]; omega
  have htj : J ≤ t - 1 := by dsimp [t, normalizationCopies]; omega
  have hprod : t * (t - 1) ≤ k * (k - 1) :=
    Nat.mul_le_mul htk (by omega)
  have hkpred : k - 1 + 1 = k := by omega
  have hksq : 1 ≤ k ^ 2 := by nlinarith
  have hksqpred : k ^ 2 - 1 + 1 = k ^ 2 := by omega
  have hrow : t * M + d ≤ k ^ 2 - 1 := by
    have hmul := Nat.mul_le_mul_left t htm
    nlinarith
  have hcol : t * J + d ≤ k ^ 2 - 1 := by
    have hmul := Nat.mul_le_mul_left t htj
    nlinarith
  have hsquare := Nat.pow_le_pow_left hlo 2
  have hdim : 128 * (k ^ 2 - 1) ≤ N ^ 2 := by nlinarith
  exact ⟨hlegal, hd, by omega, hrow, hcol, hdim⟩

theorem normalization_dimensions (M J K : Nat) (hK : 0 < K) (hM : 0 < M) :
    let t := normalizationCopies M J
    let N := normalizationIndex M J K
    let d := normalizationSingletons M J K
    0 < t * M + d ∧ t * M + d ≤ N ^ 2 ∧ t * J + d ≤ N ^ 2 := by
  have h := normalization_arithmetic M J K hK
  have ht : 0 < normalizationCopies M J := by unfold normalizationCopies; omega
  have hpos := Nat.mul_pos ht hM
  dsimp only at h ⊢
  omega

/-- The actual independent copies followed by fresh forced singleton elements. -/
def normalizedRectangular {J M : Nat} (S : Fin M → Fin J → Int) (K : Nat) :
    Fin (normalizationCopies M J * M + normalizationSingletons M J K) →
      Fin (normalizationCopies M J * J + normalizationSingletons M J K) → Int :=
  forcedSingletons (repeatedMatrix S (normalizationCopies M J)) (normalizationSingletons M J K)

/-- The original square source, padded only by zero columns and duplicated rows. -/
def normalizedExactCover {J M : Nat} (S : Fin M → Fin J → Int) (K : Nat)
    (hK : 0 < K) (hM : 0 < M) :
    Fin (normalizationIndex M J K ^ 2) → Fin (normalizationIndex M J K ^ 2) → Int :=
  let h := normalization_dimensions M J K hK hM
  squarePadding (normalizedRectangular S K) (normalizationIndex M J K ^ 2) h.1 h.2.1 h.2.2

theorem normalizedExactCover_binary {J M : Nat} (S : Fin M → Fin J → Int)
    (hS : BinaryMatrix S) (K : Nat) (hK : 0 < K) (hM : 0 < M) :
    BinaryMatrix (normalizedExactCover S K hK hM) := by
  unfold normalizedExactCover
  apply squarePadding_binary
  exact forcedSingletons_binary _ (repeated_binary S hS _) _

theorem normalizedExactCover_yes {J M : Nat} (S : Fin M → Fin J → Int)
    (K : Nat) (hK : 0 < K) (hM : 0 < M) (hyes : Yes (16 * K) S) :
    Yes (normalizationIndex M J K) (normalizedExactCover S K hK hM) := by
  have ha := normalization_arithmetic M J K hK
  dsimp only at ha
  have hrep := repeated_yes (16 * K) (normalizationCopies M J) S (by omega) hyes
  have hrep' : Yes (16 * normalizationWeight M J K)
      (repeatedMatrix S (normalizationCopies M J)) := by
    convert hrep using 1 ; unfold normalizationWeight ; ring
  have hforce := forcedSingletons_yes (normalizationWeight M J K)
    (normalizationSingletons M J K) _ hrep'
  have hindex : 16 * (normalizationWeight M J K + normalizationSingletons M J K) =
      normalizationIndex M J K := by
    rw [ha.2.1]
    exact Nat.mul_div_cancel' (legalIndex_divisible_sixteen _ ha.1)
  rw [hindex] at hforce
  unfold normalizedExactCover
  apply squarePadding_yes
  exact hforce

theorem normalizedExactCover_no {J M : Nat} (S : Fin M → Fin J → Int)
    (hS : BinaryMatrix S) (K : Nat) (hK : 0 < K) (hM : 0 < M)
    (hgap : CoverGapNo S K) :
    No (normalizationIndex M J K) (normalizedExactCover S K hK hM) := by
  have ha := normalization_arithmetic M J K hK
  dsimp only at ha
  have hrep := repeated_no (32 * K) (normalizationCopies M J) S
    (coverGapNo_integer_no S hS K hgap)
  have hforce := forcedSingletons_no (normalizationCopies M J * (32 * K))
    (normalizationSingletons M J K) _ hrep
  unfold normalizedExactCover
  apply squarePadding_no
  intro c hc
  have hn := hforce c hc
  have hbound : normalizationIndex M J K ≤ normalizationCopies M J * (32 * K) +
      normalizationSingletons M J K := by
    have heq : normalizationCopies M J * (32 * K) = 32 * normalizationWeight M J K := by
      unfold normalizationWeight
      ring
    rw [heq]
    exact Nat.le_of_lt ha.2.2.1
  exact le_trans (by exact_mod_cast hbound) hn

theorem normalizedExactCover_rank {J M : Nat} (S : Fin M → Fin J → Int)
    (K : Nat) (hK : 0 < K) (hM : 0 < M) :
    16 * rationalRank (normalizedExactCover S K hK hM) ≤ normalizationIndex M J K ^ 2 := by
  have ha := normalization_arithmetic M J K hK
  dsimp only at ha
  have hr : rationalRank (normalizedExactCover S K hK hM) ≤
      normalizationCopies M J * M + normalizationSingletons M J K := by
    unfold normalizedExactCover
    exact squarePadding_rank_le _ _ _ _ _
  nlinarith [ha.2.2.2.1, ha.2.2.2.2.2]

/-- The finite combinatorial interface now reaches both actual original checks.
A published NP-hard gap reduction would need to supply the input promise;
that external complexity-theoretic theorem is not assumed or proved here. -/
theorem normalizedExactCover_checks {J M : Nat} (S : Fin M → Fin J → Int)
    (hS : BinaryMatrix S) (K : Nat) (hK : 0 < K) (hM : 0 < M) :
    let N := normalizationIndex M J K
    let hN := legalIndex_ge_sixteen N (normalization_arithmetic M J K hK).1
    let S' := normalizedExactCover S K hK hM
    let p := generatedSourceParameters N hN
    (Yes (16 * K) S → ∃ u : BinaryWord (SourceEncoding.bitLength (N ^ 2) 256 p.radius),
      SourceEncoding.sourceVerifier p.radius p.scale S' u = true) ∧
    (CoverGapNo S K → ∀ y : Fin (N ^ 2) → Fin 256 → Int,
      finalSourceCheck (z := p.width - 2 * N ^ 2) p S' y = false) := by
  dsimp only
  constructor
  · intro hyes
    apply generated_yes_sourceVerifier _ _ (by decide)
    exact normalizedExactCover_yes S K hK hM hyes
  · intro hno y
    apply generated_no_finalSourceCheck _ _ (by decide)
    · exact normalizedExactCover_no S hS K hK hM hno
    · omega
    · exact normalizedExactCover_binary S hS K hK hM

end NuSeal.SourcePromise
