import Theoretical.Source.FixedNormalizationCircuit
import Theoretical.Transfer.BinaryCoverNormalization
import Theoretical.Transfer.NumberedFixedCover

/-! Compose the fixed-dimension three-NAND normalizer with the actual
structured-numbered cover. All exceptional local-NO inputs retain their
coordinate spaces. This does not construct the preceding CSP-to-cover circuit. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace NuSeal.Exploration.FixedNormalizationSource
open SourcePromise HolensteinBridge.TotalSource BinaryCoverNormalization

def source (B : BinaryCover) (hM : 0 < B.rows) : SquareSource :=
  ⟨normalizationIndex B.rows B.columns B.threshold,
    normalizedExactCover (integerMatrix B) B.threshold B.threshold_pos hM⟩

theorem source_legal (B : BinaryCover) (hM : 0 < B.rows) : LegalIndex (source B hM).index :=
  (normalization_arithmetic B.rows B.columns B.threshold B.threshold_pos).1

theorem source_binary (B : BinaryCover) (hM : 0 < B.rows) :
    BinaryMatrix (source B hM).matrix :=
  normalizedExactCover_binary (integerMatrix B) (integerMatrix_binary B)
    B.threshold B.threshold_pos hM

theorem source_rank (B : BinaryCover) (hM : 0 < B.rows) :
    16 * rationalRank (source B hM).matrix ≤ (source B hM).index ^ 2 :=
  normalizedExactCover_rank (integerMatrix B) B.threshold B.threshold_pos hM

theorem source_index_bound (B : BinaryCover) (hM : 0 < B.rows) :
    (source B hM).index < 32 * (B.rows + B.columns + 1) * B.columns :=
  FixedNormalizationCircuit.index_lt_polynomial _ _ _ B.threshold_pos B.threshold_le_columns

theorem source_yes (B : BinaryCover) (hM : 0 < B.rows) (hy : B.Yes) :
    Yes (source B hM).index (source B hM).matrix :=
  normalizedExactCover_yes (integerMatrix B) B.threshold B.threshold_pos hM (integerMatrix_yes B hy)

theorem source_no (B : BinaryCover) (hM : 0 < B.rows) (hn : B.No) :
    No (source B hM).index (source B hM).matrix :=
  normalizedExactCover_no (integerMatrix B) (integerMatrix_binary B)
    B.threshold B.threshold_pos hM (integerMatrix_no B hn)

def encode (B : BinaryCover) : Fin (B.rows * B.columns) → Bool := fun i =>
  let rc := finProdFinEquiv.symm i
  B.entry rc.1 rc.2

theorem inputMatrix_encode (B : BinaryCover) :
    FixedNormalizationCircuit.inputMatrix (encode B) = integerMatrix B := by
  funext r c
  simp [FixedNormalizationCircuit.inputMatrix, encode, FixedNormalizationCircuit.boolInt,
    integerMatrix]

/-- Evaluation reaches this source's actual matrix, using only its incidence
bits as inputs. No promise or local-satisfiability test is part of the circuit. -/
theorem source_circuit_eval (B : BinaryCover) (hM : 0 < B.rows)
    (r c : Fin ((source B hM).index ^ 2)) :
    FixedNormalizationCircuit.boolInt
      ((FixedNormalizationCircuit.circuit B.rows B.columns B.threshold hM
        B.threshold_pos B.threshold_le_columns).eval (encode B) (finProdFinEquiv (r, c))) =
      (source B hM).matrix r c := by
  have h := FixedNormalizationCircuit.circuit_eval B.rows B.columns B.threshold hM
    B.threshold_pos B.threshold_le_columns (encode B) r c
  rw [inputMatrix_encode] at h
  exact h

theorem source_checks (B : BinaryCover) (hM : 0 < B.rows) :
    let out := source B hM
    let hN := legalIndex_ge_sixteen out.index (source_legal B hM)
    let p := generatedSourceParameters out.index hN
    (B.Yes → ∃ u : BinaryWord (SourceEncoding.bitLength (out.index ^ 2) 256 p.radius),
      SourceEncoding.sourceVerifier p.radius p.scale out.matrix u = true) ∧
    (B.No → ∀ y : Fin (out.index ^ 2) → Fin 256 → Int,
      finalSourceCheck (z := p.width - 2 * out.index ^ 2) p out.matrix y = false) := by
  have h := normalizedExactCover_checks (integerMatrix B) (integerMatrix_binary B)
    B.threshold B.threshold_pos hM
  exact ⟨fun hy => h.1 (integerMatrix_yes B hy), fun hn => h.2 (integerMatrix_no B hn)⟩

noncomputable section
variable {α : Type} [Fintype α] [Nonempty α] [Complexity.NumEnc α]

def numberedSource (R : Complexity.RegCSP α) [Complexity.NumEnc R.graph.V]
    [Complexity.NumEnc R.graph.D] (hV : 0 < R.graph.order) (t : Nat) : SquareSource :=
  source (NumberedFixedCover.cover R hV t) (NumberedFixedCover.rows_pos R hV t)

/-- The normalized index depends only on public order, degree, alphabet and
repetition count, even when a local constraint is empty. -/
theorem numberedSource_index (R : Complexity.RegCSP α) [Complexity.NumEnc R.graph.V]
    [Complexity.NumEnc R.graph.D] (hV : 0 < R.graph.order) (t : Nat) :
    (numberedSource R hV t).index = normalizationIndex
      ((RegularConstraintGame.edgeCount R.graph.order R.graph.deg) ^ t *
        (SmallPartitionSystem.points ((Fintype.card α) ^ t) 128).card)
      ((R.graph.order * R.graph.deg) ^ t * (Fintype.card α) ^ t +
        (R.graph.order * R.graph.deg) ^ t * (Fintype.card α * Fintype.card α) ^ t)
      (2 * (R.graph.order * R.graph.deg) ^ t) := by
  change normalizationIndex _ _ _ = _
  obtain ⟨hr, hc, hk⟩ := NumberedFixedCover.dimensions R hV t
  rw [hr, hc, hk]

/-- Actual fixed-dimension normalized source promises for the numbered PCP
endpoint, with one positive repetition count preceding every input. -/
theorem fixed_numbered_source_gap32 (gap : ℚ) (hgap : 0 < gap) :
    ∃ t : Nat, 0 < t ∧ ∀ (R : Complexity.RegCSP α)
      [Complexity.NumEnc R.graph.V] [Complexity.NumEnc R.graph.D] (hV : 0 < R.graph.order),
      let out := numberedSource R hV t
      LegalIndex out.index ∧ BinaryMatrix out.matrix ∧
      16 * rationalRank out.matrix ≤ out.index ^ 2 ∧
      (R.Satisfiable → Yes out.index out.matrix) ∧
      (gap ≤ R.unsatVal → No out.index out.matrix) := by
  obtain ⟨t, ht, hcov⟩ := NumberedFixedCover.fixed_gap32 (α := α) gap hgap
  refine ⟨t, ht, fun R _ _ hV => ?_⟩
  exact ⟨source_legal _ _, source_binary _ _, source_rank _ _,
    fun hy => source_yes _ _ ((hcov R hV).1 hy),
    fun hn => source_no _ _ ((hcov R hV).2 hn)⟩

end
end NuSeal.Exploration.FixedNormalizationSource
