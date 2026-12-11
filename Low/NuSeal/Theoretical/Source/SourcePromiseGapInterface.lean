import Theoretical.Source.SourcePromiseBranches

/-!
# Exact finite interface to the external exact-cover gap theorem

Reference checked against the author's PDF, page 5, Proposition 6:
https://www.di.ens.fr/~stern/data/St49b.pdf#page=5
The stated YES cover has exactly K sets, and every NO cover has at least cK
sets. The source result is a SAT-to-set-cover polynomial-time reduction.
The printed proposition says integer K. BGLR, Section 4.1, Lemma 4.1
(https://cseweb.ucsd.edu/~mihir/papers/epcp.pdf#page=10) uses the positive
question-space count as its ordinary-cover threshold. The exact positive-
threshold gap32 Karp reduction remains an external, unformalized interface;
its PCP proof and resource bounds are not installed as axioms here. No
efficient SAT-witness-to-cover transformer is needed for this Karp interface.

Here K > 0 is explicit. The exact-cover YES predicate below counts exactly K
selected columns. The NO predicate quantifies over every covering subfamily,
without disjointness. This file proves the entire finite normalization from
that combinatorial interface to the existing executable original checks.
-/
namespace NuSeal.SourcePromise
open scoped BigOperators

/-- Each element belongs to exactly one selected set. Empty selected sets are
allowed, just as in a subfamily of an arbitrary set-cover instance. -/
def ExactCover {J M : Nat} (S : Fin M → Fin J → Int) (U : Finset (Fin J)) : Prop :=
  ∀ j, ∃! i, i ∈ U ∧ S j i = 1

def coverSelector {J : Nat} (U : Finset (Fin J)) : Fin J → Int :=
  fun i => if i ∈ U then 1 else 0

theorem coverSelector_binary {J : Nat} (U : Finset (Fin J)) :
    BinaryVector (coverSelector U) := by
  intro i
  unfold coverSelector
  split <;> simp

theorem coverSelector_norm {J : Nat} (U : Finset (Fin J)) :
    coeffNormSq (coverSelector U) = U.card := by
  simp [coeffNormSq, coverSelector, ite_pow]

theorem coverSelector_rows {J M : Nat} (S : Fin M → Fin J → Int)
    (hS : BinaryMatrix S) (U : Finset (Fin J)) (hU : ExactCover S U) :
    ∀ j, rowEval S (coverSelector U) j = 1 := by
  intro j
  obtain ⟨i, ⟨hi, hSi⟩, huniq⟩ := hU j
  unfold rowEval
  rw [Finset.sum_eq_single i]
  · simp [coverSelector, hi, hSi]
  · intro i' _ hne
    by_cases hm : i' ∈ U
    · rcases hS j i' with h0 | h1
      · simp [h0]
      · exact False.elim (hne (huniq i' ⟨hm, h1⟩))
    · simp [coverSelector, hm]
  · simp

/-- A supplied exact cover is explicitly mapped to its binary constant vector. -/
theorem exactCover_yes {J M : Nat} (S : Fin M → Fin J → Int) (hS : BinaryMatrix S)
    (U : Finset (Fin J)) (hU : ExactCover S U) (K : Nat) (hcard : U.card = K) :
    Yes (16 * K) S := by
  refine ⟨coverSelector U, coverSelector_binary U, coverSelector_rows S hS U hU, ?_⟩
  rw [coverSelector_norm, hcard]
  simp

/-- The exact combinatorial promise whose hardness remains external:
positive K is a separate input, YES means an exact cover of exactly K columns,
and NO lower-bounds the cardinality of every covering subfamily. -/
def ExactCoverGapPromise {J M : Nat} (S : Fin M → Fin J → Int) (K : Nat) : Prop :=
  (∃ U : Finset (Fin J), ExactCover S U ∧ U.card = K) ∨ CoverGapNo S K

/-- All finite consequences are proved from actual input incidence data.
This theorem neither asserts nor assumes a SAT or PCP hardness reduction. -/
theorem exactCoverGap32_to_original_checks {J M : Nat} (S : Fin M → Fin J → Int)
    (hS : BinaryMatrix S) (K : Nat) (hK : 0 < K) :
    let out := exactCoverSource S K hK
    let hN := legalIndex_ge_sixteen out.index (exactCoverSource_legal S K hK)
    let p := generatedSourceParameters out.index hN
    LegalIndex out.index ∧ BinaryMatrix out.matrix ∧
    16 * rationalRank out.matrix ≤ out.index ^ 2 ∧
    out.index ≤ max 16 (normalizationCopies M J ^ 2) ∧
    ((∃ U : Finset (Fin J), ExactCover S U ∧ U.card = K) →
      ∃ u : BinaryWord (SourceEncoding.bitLength (out.index ^ 2) 256 p.radius),
        SourceEncoding.sourceVerifier p.radius p.scale out.matrix u = true) ∧
    (CoverGapNo S K → ∀ y : Fin (out.index ^ 2) → Fin 256 → Int,
      finalSourceCheck (z := p.width - 2 * out.index ^ 2) p out.matrix y = false) := by
  dsimp only
  refine ⟨exactCoverSource_legal S K hK, exactCoverSource_binary S hS K hK,
    exactCoverSource_rank S K hK, exactCoverSource_index_bound S K hK, ?_,
    (exactCoverSource_checks S hS K hK).2⟩
  rintro ⟨U, hU, hcard⟩
  exact (exactCoverSource_checks S hS K hK).1 (exactCover_yes S hS U hU K hcard)

end NuSeal.SourcePromise
