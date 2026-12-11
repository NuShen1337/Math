import Theoretical.Source.SourcePromiseExactCover

/-!
# Explicit fixed branches for positive-threshold exact-cover normalization

Uncovered elements are sent to the fixed NO source. Once all elements are
covered, the M=0 or J<32K branches are fixed YES within the exact-cover promise.
The remaining branch is the proved copies-plus-singletons construction.
-/
namespace NuSeal.SourcePromise
open scoped BigOperators

/-- Select existing rows, allowing repetition without changing their RHS. -/
def selectRows {J M T : Nat} (S : Fin M → Fin J → Int) (f : Fin T → Fin M) :
    Fin T → Fin J → Int := fun j => S (f j)

theorem selectRows_row {J M T : Nat} (S : Fin M → Fin J → Int) (f : Fin T → Fin M)
    (c : Fin J → Int) (j : Fin T) : rowEval (selectRows S f) c j = rowEval S c (f j) := rfl

theorem selectRows_rank_le {J M T : Nat} (S : Fin M → Fin J → Int)
    (f : Fin T → Fin M) : rationalRank (selectRows S f) ≤ rationalRank S := by
  let A : Matrix (Fin T) (Fin M) ℚ := fun j i => if i = f j then 1 else 0
  have heq : rationalMatrix (selectRows S f) = A * rationalMatrix S := by
    ext j i
    rw [Matrix.mul_apply]
    simp [rationalMatrix, selectRows, A]
  unfold rationalRank
  rw [heq]
  exact Matrix.rank_mul_le_right _ _

/-- N=16 fixed YES source: its first column is one in every row. -/
def fixedYes : Fin (16 ^ 2) → Fin (16 ^ 2) → Int :=
  zeroColumns (fun _ : Fin 256 => fun _ : Fin 1 => 1) 255

theorem fixedYes_binary : BinaryMatrix fixedYes := by
  apply zeroColumns_binary
  intro j i
  exact Or.inr rfl

theorem fixedYes_yes : Yes 16 fixedYes := by
  apply zeroColumns_yes
  refine ⟨fun _ => 1, fun _ => Or.inr rfl, ?_, ?_⟩
  · intro j
    simp [rowEval]
  · norm_num [coeffNormSq]

theorem fixedYes_rank : 16 * rationalRank fixedYes ≤ 16 ^ 2 := by
  have h := (zeroColumns_rank_le (fun _ : Fin 256 => fun _ : Fin 1 => 1) 255).trans
    (Matrix.rank_le_width (rationalMatrix (fun _ : Fin 256 => fun _ : Fin 1 => 1)))
  change rationalRank fixedYes ≤ 1 at h
  omega

def identityIncidence (n : Nat) : Fin n → Fin n → Int := fun j i => if i = j then 1 else 0

/-- N=16 fixed NO: each of e₁,...,e₁₆ appears sixteen times, plus zero columns. -/
def fixedNo : Fin (16 ^ 2) → Fin (16 ^ 2) → Int :=
  selectRows (zeroColumns (identityIncidence 16) 240)
    (fun j => ((finProdFinEquiv : Fin 16 × Fin 16 ≃ Fin (16 * 16)).symm j).2)

theorem identityIncidence_binary (n : Nat) : BinaryMatrix (identityIncidence n) := by
  intro j i
  unfold identityIncidence
  split <;> simp

theorem fixedNo_binary : BinaryMatrix fixedNo := by
  intro j i
  unfold fixedNo selectRows
  exact zeroColumns_binary _ (identityIncidence_binary 16) 240 _ _

theorem fixedNo_no : No 16 fixedNo := by
  intro c hc
  have hcoord : ∀ i : Fin 16, c (Fin.castAdd 240 i) = 1 := by
    intro i
    have h := hc (finProdFinEquiv ((0 : Fin 16), i))
    change rowEval (selectRows (zeroColumns (identityIncidence 16) 240)
      (fun j => ((finProdFinEquiv : Fin 16 × Fin 16 ≃ Fin 256).symm j).2)) c
        (finProdFinEquiv ((0 : Fin 16), i)) = 1 at h
    rw [selectRows_row] at h
    simp only [Equiv.symm_apply_apply] at h
    rw [zeroColumns_row] at h
    simpa [identityIncidence, rowEval] using h
  have hnorm : coeffNormSq (fun i : Fin 16 => c (Fin.castAdd 240 i)) = 16 := by
    simp [coeffNormSq, hcoord]
  change (16 : Int) ≤ coeffNormSq c
  exact hnorm.symm.le.trans (prefix_norm_le (r := 16) (z := 240) c)

theorem fixedNo_rank : 16 * rationalRank fixedNo ≤ 16 ^ 2 := by
  have h := (selectRows_rank_le (zeroColumns (identityIncidence 16) 240)
    (fun j : Fin 256 => ((finProdFinEquiv : Fin 16 × Fin 16 ≃ Fin 256).symm j).2)).trans
      ((zeroColumns_rank_le _ _).trans (Matrix.rank_le_width (rationalMatrix (identityIncidence 16))))
  change rationalRank fixedNo ≤ 16 at h
  omega

def HasUncovered {J M : Nat} (S : Fin M → Fin J → Int) : Prop :=
  ∃ j, ∀ i, S j i ≠ 1

instance {J M : Nat} (S : Fin M → Fin J → Int) : Decidable (HasUncovered S) := by
  unfold HasUncovered
  infer_instance

theorem yes_no_uncovered {J M : Nat} (S : Fin M → Fin J → Int) (hS : BinaryMatrix S)
    (N : Nat) (hyes : Yes N S) : ¬ HasUncovered S := by
  obtain ⟨c, _, hc, _⟩ := hyes
  intro ⟨j, hj⟩
  obtain ⟨i, _, hi⟩ := integer_solution_support_covers S hS c hc j
  exact hj i hi

theorem uncovered_has_no_integer_solution {J M : Nat} (S : Fin M → Fin J → Int)
    (hS : BinaryMatrix S) (h : HasUncovered S) (N : Nat) : No N S := by
  intro c hc
  obtain ⟨j, hj⟩ := h
  obtain ⟨i, _, hi⟩ := integer_solution_support_covers S hS c hc j
  exact False.elim (hj i hi)

theorem no_uncovered_all_cover {J M : Nat} (S : Fin M → Fin J → Int)
    (h : ¬ HasUncovered S) : Covers S Finset.univ := by
  intro j
  have hj : ∃ i, S j i = 1 := by
    by_contra hn
    exact h ⟨j, by simpa using hn⟩
  obtain ⟨i, hi⟩ := hj
  exact ⟨i, Finset.mem_univ _, hi⟩

theorem gapNo_excludes_small_branch {J M : Nat} (S : Fin M → Fin J → Int)
    (K : Nat) (hK : 0 < K) (hcover : ¬ HasUncovered S) (hgap : CoverGapNo S K) :
    M ≠ 0 ∧ 32 * K ≤ J := by
  constructor
  · intro hM
    have he : Covers S ∅ := by
      intro j
      have hj := j.isLt
      omega
    have h := hgap ∅ he
    simp at h
    omega
  · have h := hgap Finset.univ (no_uncovered_all_cover S hcover)
    simpa using h

/-- Only data: neither promises nor hardness are fields of the output object. -/
structure SquareSource where
  index : Nat
  matrix : Fin (index ^ 2) → Fin (index ^ 2) → Int

/-- The specified finite branches, with nonempty-row padding in the main case. -/
def exactCoverSource {J M : Nat} (S : Fin M → Fin J → Int) (K : Nat) (hK : 0 < K) :
    SquareSource :=
  if HasUncovered S then ⟨16, fixedNo⟩
  else if hsmall : M = 0 ∨ J < 32 * K then ⟨16, fixedYes⟩
  else ⟨normalizationIndex M J K,
    normalizedExactCover S K hK (by have h := not_or.mp hsmall; omega)⟩

theorem exactCoverSource_uncovered {J M : Nat} (S : Fin M → Fin J → Int)
    (K : Nat) (hK : 0 < K) (hc : HasUncovered S) :
    exactCoverSource S K hK = ⟨16, fixedNo⟩ := by simp [exactCoverSource, hc]

theorem exactCoverSource_small {J M : Nat} (S : Fin M → Fin J → Int)
    (K : Nat) (hK : 0 < K) (hc : ¬ HasUncovered S) (hs : M = 0 ∨ J < 32 * K) :
    exactCoverSource S K hK = ⟨16, fixedYes⟩ := by simp [exactCoverSource, hc, hs]

theorem exactCoverSource_large {J M : Nat} (S : Fin M → Fin J → Int)
    (K : Nat) (hK : 0 < K) (hc : ¬ HasUncovered S) (hs : ¬ (M = 0 ∨ J < 32 * K)) :
    exactCoverSource S K hK = ⟨normalizationIndex M J K,
      normalizedExactCover S K hK (by omega)⟩ := by simp [exactCoverSource, hc, hs]

theorem exactCoverSource_legal {J M : Nat} (S : Fin M → Fin J → Int)
    (K : Nat) (hK : 0 < K) : LegalIndex (exactCoverSource S K hK).index := by
  unfold exactCoverSource
  split
  · exact ⟨4, by decide, rfl⟩
  · split
    · exact ⟨4, by decide, rfl⟩
    · exact (normalization_arithmetic M J K hK).1

theorem exactCoverSource_binary {J M : Nat} (S : Fin M → Fin J → Int)
    (hS : BinaryMatrix S) (K : Nat) (hK : 0 < K) :
    BinaryMatrix (exactCoverSource S K hK).matrix := by
  by_cases hc : HasUncovered S
  · rw [exactCoverSource_uncovered S K hK hc]
    exact fixedNo_binary
  · by_cases hs : M = 0 ∨ J < 32 * K
    · rw [exactCoverSource_small S K hK hc hs]
      exact fixedYes_binary
    · rw [exactCoverSource_large S K hK hc hs]
      exact normalizedExactCover_binary S hS K hK (by omega)

theorem exactCoverSource_yes {J M : Nat} (S : Fin M → Fin J → Int)
    (hS : BinaryMatrix S) (K : Nat) (hK : 0 < K) (hyes : Yes (16 * K) S) :
    Yes (exactCoverSource S K hK).index (exactCoverSource S K hK).matrix := by
  have hc := yes_no_uncovered S hS _ hyes
  by_cases hs : M = 0 ∨ J < 32 * K
  · rw [exactCoverSource_small S K hK hc hs]
    exact fixedYes_yes
  · rw [exactCoverSource_large S K hK hc hs]
    exact normalizedExactCover_yes S K hK (by omega) hyes

theorem exactCoverSource_no {J M : Nat} (S : Fin M → Fin J → Int)
    (hS : BinaryMatrix S) (K : Nat) (hK : 0 < K) (hgap : CoverGapNo S K) :
    No (exactCoverSource S K hK).index (exactCoverSource S K hK).matrix := by
  by_cases hc : HasUncovered S
  · rw [exactCoverSource_uncovered S K hK hc]
    exact fixedNo_no
  · have hlarge := gapNo_excludes_small_branch S K hK hc hgap
    have hs : ¬ (M = 0 ∨ J < 32 * K) := by omega
    rw [exactCoverSource_large S K hK hc hs]
    exact normalizedExactCover_no S hS K hK (by omega) hgap

theorem exactCoverSource_rank {J M : Nat} (S : Fin M → Fin J → Int)
    (K : Nat) (hK : 0 < K) :
    16 * rationalRank (exactCoverSource S K hK).matrix ≤ (exactCoverSource S K hK).index ^ 2 := by
  by_cases hc : HasUncovered S
  · rw [exactCoverSource_uncovered S K hK hc]
    exact fixedNo_rank
  · by_cases hs : M = 0 ∨ J < 32 * K
    · rw [exactCoverSource_small S K hK hc hs]
      exact fixedYes_rank
    · have hh := normalizedExactCover_rank S K hK (by omega)
      exact (congrArg (fun out : SquareSource =>
        16 * rationalRank out.matrix ≤ out.index ^ 2)
        (exactCoverSource_large S K hK hc hs)).mpr hh

/-- The small-J branch keeps the dimension polynomial even when K is binary
encoded: on the main branch, 32K ≤ J implies N < (M+J+1)². -/
theorem exactCoverSource_index_bound {J M : Nat} (S : Fin M → Fin J → Int)
    (K : Nat) (hK : 0 < K) :
    (exactCoverSource S K hK).index ≤ max 16 (normalizationCopies M J ^ 2) := by
  unfold exactCoverSource
  split
  · exact le_max_left _ _
  · split
    · exact le_max_left _ _
    · rename_i hsmall
      have hJ : 32 * K ≤ J := by omega
      have ht : 0 < normalizationCopies M J := by unfold normalizationCopies; omega
      have hK' : 0 < normalizationWeight M J K := Nat.mul_pos ht hK
      have hN := pow_clog_lt_twice (16 * normalizationWeight M J K) (by omega)
      change normalizationIndex M J K ≤ max 16 (normalizationCopies M J ^ 2)
      have hNK : normalizationIndex M J K < 32 * normalizationWeight M J K := by
        change 2 ^ Nat.clog 2 (16 * normalizationWeight M J K) < 32 * normalizationWeight M J K
        omega
      have hmul := Nat.mul_le_mul_left (normalizationCopies M J) hJ
      have hJt : J ≤ normalizationCopies M J := by unfold normalizationCopies; omega
      have hmul' := Nat.mul_le_mul_left (normalizationCopies M J) hJt
      have hbound : normalizationIndex M J K ≤ normalizationCopies M J ^ 2 := by
        unfold normalizationWeight at hNK
        nlinarith
      exact hbound.trans (le_max_right _ _)

/-- All branches of the explicit gap normalizer reach the real source verifier
and the original final check, without any target-hardness or source-hardness axiom. -/
theorem exactCoverSource_checks {J M : Nat} (S : Fin M → Fin J → Int)
    (hS : BinaryMatrix S) (K : Nat) (hK : 0 < K) :
    let out := exactCoverSource S K hK
    let hN := legalIndex_ge_sixteen out.index (exactCoverSource_legal S K hK)
    let p := generatedSourceParameters out.index hN
    (Yes (16 * K) S → ∃ u : BinaryWord (SourceEncoding.bitLength (out.index ^ 2) 256 p.radius),
      SourceEncoding.sourceVerifier p.radius p.scale out.matrix u = true) ∧
    (CoverGapNo S K → ∀ y : Fin (out.index ^ 2) → Fin 256 → Int,
      finalSourceCheck (z := p.width - 2 * out.index ^ 2) p out.matrix y = false) := by
  dsimp only
  constructor
  · intro hyes
    apply generated_yes_sourceVerifier _ _ (by decide)
    exact exactCoverSource_yes S hS K hK hyes
  · intro hno y
    apply generated_no_finalSourceCheck _ _ (by decide)
    · exact exactCoverSource_no S hS K hK hno
    · omega
    · exact exactCoverSource_binary S hS K hK

end NuSeal.SourcePromise
