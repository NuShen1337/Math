import Theoretical.Source.HolensteinBridgeTotalSource
import Theoretical.Transfer.PositiveExactCoverAdapter

/-!
# The actual finite binary-cover map reaches the original source promise

`BinaryCover` is converted entry by entry to an integer binary matrix and
passed to the existing `SourcePromise.exactCoverSource`. The YES input already
selects exactly K columns, so no empty-column padding is needed. The strict
ordinary-cover lower bound implies the normalizer's weak lower bound.

This closes finite semantic obligations, including all exceptional branches,
for the actual square source and its original executable checks. It does not
provide a uniform polynomial-time implementation or circuit family. In
particular, the upstream finite enumeration uses `Fintype.equivFin` and the
total game-to-cover map is noncomputable.
-/
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace NuSeal.Exploration.BinaryCoverNormalization
open HolensteinBridge.TotalSource

/-- Change only the codomain of each Boolean incidence entry. -/
def integerMatrix (S : BinaryCover) : Fin S.rows → Fin S.columns → Int :=
  fun r c => if S.entry r c then 1 else 0

@[simp] theorem integerMatrix_one_iff (S : BinaryCover)
    (r : Fin S.rows) (c : Fin S.columns) :
    integerMatrix S r c = 1 ↔ S.entry r c = true := by
  cases h : S.entry r c <;> simp [integerMatrix, h]

theorem integerMatrix_binary (S : BinaryCover) : BinaryMatrix (integerMatrix S) := by
  intro r c
  cases h : S.entry r c <;> simp [integerMatrix, h]

theorem integerMatrix_covers_iff (S : BinaryCover) (U : Finset (Fin S.columns)) :
    SourcePromise.Covers (integerMatrix S) U ↔ S.Covers U := by
  simp only [SourcePromise.Covers, BinaryCover.Covers, integerMatrix_one_iff]

theorem integerMatrix_exactCover_iff (S : BinaryCover) (U : Finset (Fin S.columns)) :
    SourcePromise.ExactCover (integerMatrix S) U ↔ S.ExactCovers U := by
  simp only [SourcePromise.ExactCover, BinaryCover.ExactCovers, integerMatrix_one_iff]

theorem integerMatrix_yes (S : BinaryCover) (hyes : S.Yes) :
    SourcePromise.Yes (16 * S.threshold) (integerMatrix S) := by
  obtain ⟨U, hcard, hexact⟩ := hyes
  exact SourcePromise.exactCover_yes _ (integerMatrix_binary S) U
    ((integerMatrix_exactCover_iff S U).mpr hexact) S.threshold hcard

theorem integerMatrix_strict_no (S : BinaryCover) (hno : S.No) :
    SourcePromise.StrictCoverGapNo (integerMatrix S) S.threshold := by
  intro U hU
  exact hno U ((integerMatrix_covers_iff S U).mp hU)

theorem integerMatrix_no (S : BinaryCover) (hno : S.No) :
    SourcePromise.CoverGapNo (integerMatrix S) S.threshold := by
  intro U hU
  exact Nat.le_of_lt (integerMatrix_strict_no S hno U hU)

/-- The existing actual square-source construction, with its explicit branches. -/
def normalizedSource (S : BinaryCover) : SourcePromise.SquareSource :=
  SourcePromise.exactCoverSource (integerMatrix S) S.threshold S.threshold_pos

theorem normalizedSource_legal (S : BinaryCover) :
    SourcePromise.LegalIndex (normalizedSource S).index :=
  SourcePromise.exactCoverSource_legal _ _ _

theorem normalizedSource_binary (S : BinaryCover) :
    BinaryMatrix (normalizedSource S).matrix :=
  SourcePromise.exactCoverSource_binary _ (integerMatrix_binary S) _ _

theorem normalizedSource_rank (S : BinaryCover) :
    16 * SourcePromise.rationalRank (normalizedSource S).matrix ≤
      (normalizedSource S).index ^ 2 :=
  SourcePromise.exactCoverSource_rank _ _ _

theorem normalizedSource_index_bound (S : BinaryCover) :
    (normalizedSource S).index ≤ max 16 ((S.rows + S.columns + 1) ^ 2) :=
  SourcePromise.exactCoverSource_index_bound _ _ _

theorem normalizedSource_yes (S : BinaryCover) (hyes : S.Yes) :
    SourcePromise.Yes (normalizedSource S).index (normalizedSource S).matrix :=
  SourcePromise.exactCoverSource_yes _ (integerMatrix_binary S) _ _
    (integerMatrix_yes S hyes)

theorem normalizedSource_no (S : BinaryCover) (hno : S.No) :
    SourcePromise.No (normalizedSource S).index (normalizedSource S).matrix :=
  SourcePromise.exactCoverSource_no _ (integerMatrix_binary S) _ _
    (integerMatrix_no S hno)

/-- The real witness verifier and original final source check, without changing
the generated radius, scale, or coefficient dimension. -/
theorem normalizedSource_checks (S : BinaryCover) :
    let out := normalizedSource S
    let hN := SourcePromise.legalIndex_ge_sixteen out.index (normalizedSource_legal S)
    let p := generatedSourceParameters out.index hN
    (S.Yes → ∃ u : BinaryWord (SourceEncoding.bitLength (out.index ^ 2) 256 p.radius),
      SourceEncoding.sourceVerifier p.radius p.scale out.matrix u = true) ∧
    (S.No → ∀ y : Fin (out.index ^ 2) → Fin 256 → Int,
      finalSourceCheck (z := p.width - 2 * out.index ^ 2) p out.matrix y = false) := by
  have h := SourcePromise.exactCoverSource_checks (integerMatrix S)
    (integerMatrix_binary S) S.threshold S.threshold_pos
  exact ⟨fun hy => h.1 (integerMatrix_yes S hy), fun hn => h.2 (integerMatrix_no S hn)⟩

noncomputable section
variable {α : Type} [Fintype α] [Nonempty α]

/-- A total finite semantic source map on actual upstream regular CSPs. -/
def totalNormalizedSource (t : Nat) (R : Complexity.RegCSP α) : SourcePromise.SquareSource :=
  normalizedSource (totalCover t R)

/-- An explicit polynomial in the input graph dimensions when t and the
alphabet are fixed. This is a cardinality budget, not a time bound. -/
def totalDimensionBudget (t : Nat) (R : Complexity.RegCSP α) : Nat :=
  3 + (RegularConstraintGame.edgeCount R.graph.order R.graph.deg) ^ t *
      (129 * ((Fintype.card α) ^ t + 1) ^ 128) +
    (R.graph.order * R.graph.deg) ^ t * (Fintype.card α) ^ t +
    (R.graph.order * R.graph.deg) ^ t * (Fintype.card α * Fintype.card α) ^ t

theorem totalNormalizedSource_index_bound (t : Nat) (R : Complexity.RegCSP α) :
    (totalNormalizedSource t R).index ≤ max 16 ((totalDimensionBudget t R) ^ 2) := by
  obtain ⟨hr, hc, _⟩ := totalCover_bounds t R
  have hsum : (totalCover t R).rows + (totalCover t R).columns + 1 ≤
      totalDimensionBudget t R := by
    unfold totalDimensionBudget
    omega
  exact (normalizedSource_index_bound (totalCover t R)).trans
    (max_le_max_left 16 (Nat.pow_le_pow_left hsum 2))

/-- One repetition count is chosen before every input. All semantic promises
refer to the actual original `SourcePromise` predicates, with no abstract
interface field supplied as a replacement. -/
theorem fixed_total_normalized_source_gap32 (gap : ℚ) (hgap : 0 < gap) :
    ∃ t : Nat, 0 < t ∧ ∀ R : Complexity.RegCSP α,
      let out := totalNormalizedSource t R
      SourcePromise.LegalIndex out.index ∧ BinaryMatrix out.matrix ∧
      16 * SourcePromise.rationalRank out.matrix ≤ out.index ^ 2 ∧
      out.index ≤ max 16 (((totalCover t R).rows + (totalCover t R).columns + 1) ^ 2) ∧
      (R.Satisfiable → SourcePromise.Yes out.index out.matrix) ∧
      (gap ≤ R.unsatVal → SourcePromise.No out.index out.matrix) := by
  obtain ⟨t, ht, hgapCover⟩ := fixed_total_semantic_gap32 (α := α) gap hgap
  refine ⟨t, ht, fun R => ?_⟩
  exact ⟨normalizedSource_legal _, normalizedSource_binary _, normalizedSource_rank _,
    normalizedSource_index_bound _,
    fun hy => normalizedSource_yes _ ((hgapCover R).1 hy),
    fun hn => normalizedSource_no _ ((hgapCover R).2 hn)⟩

/-- The same input-independent repetition count reaches the executable original
YES verifier and rejects every coefficient vector on NO inputs. -/
theorem fixed_total_normalized_source_checks (gap : ℚ) (hgap : 0 < gap) :
    ∃ t : Nat, 0 < t ∧ ∀ R : Complexity.RegCSP α,
      let out := totalNormalizedSource t R
      let hN := SourcePromise.legalIndex_ge_sixteen out.index
        (normalizedSource_legal (totalCover t R))
      let p := generatedSourceParameters out.index hN
      (R.Satisfiable →
        ∃ u : BinaryWord (SourceEncoding.bitLength (out.index ^ 2) 256 p.radius),
          SourceEncoding.sourceVerifier p.radius p.scale out.matrix u = true) ∧
      (gap ≤ R.unsatVal → ∀ y : Fin (out.index ^ 2) → Fin 256 → Int,
        finalSourceCheck (z := p.width - 2 * out.index ^ 2) p out.matrix y = false) := by
  obtain ⟨t, ht, hgapCover⟩ := fixed_total_semantic_gap32 (α := α) gap hgap
  refine ⟨t, ht, fun R => ?_⟩
  exact ⟨fun hy => (normalizedSource_checks _).1 ((hgapCover R).1 hy),
    fun hn => (normalizedSource_checks _).2 ((hgapCover R).2 hn)⟩

end
end NuSeal.Exploration.BinaryCoverNormalization
