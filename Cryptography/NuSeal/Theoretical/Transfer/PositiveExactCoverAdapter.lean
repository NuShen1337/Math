import Theoretical.Source.SourcePromiseGapInterface

/-! # Explicit positive-threshold exact-cover interface from the published ≤ form

Micciancio, Theory of Computing 8(22), 2012, Definition 2.5 and Theorem 2.6
(pp. 496–497) explicitly use 1≤K≤J, YES exact cover of size at most K,
and NO every ordinary cover larger than γK. Appending K zero columns changes
≤K into exactly K, without reducing any NO cover lower bound. The PCP/Karp
hardness theorem itself remains external; no hardness axiom is declared.
-/
namespace NuSeal.SourcePromise
open scoped BigOperators

/-- K new empty sets, explicitly indexed so their cardinality is retained. -/
def padEmptyColumns {J M : Nat} (S : Fin M → Fin J → Int) (K : Nat) :
    Fin M → Fin (J+K) → Int := fun j => Fin.addCases (S j) (fun _ => 0)

@[simp] theorem padEmptyColumns_left {J M : Nat} (S : Fin M → Fin J → Int)
    (K : Nat) (j : Fin M) (i : Fin J) : padEmptyColumns S K j (i.castAdd K) = S j i :=
  Fin.addCases_left i

@[simp] theorem padEmptyColumns_right {J M : Nat} (S : Fin M → Fin J → Int)
    (K : Nat) (j : Fin M) (i : Fin K) : padEmptyColumns S K j (i.natAdd J) = 0 :=
  Fin.addCases_right i

theorem padEmptyColumns_binary {J M : Nat} (S : Fin M → Fin J → Int)
    (hS : BinaryMatrix S) (K : Nat) : BinaryMatrix (padEmptyColumns S K) := by
  intro j i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa only [padEmptyColumns_left] using hS j i
  · simp only [padEmptyColumns_right, true_or]

/-- Keep the chosen old sets. -/
def oldCover {J : Nat} (U : Finset (Fin J)) (K : Nat) : Finset (Fin (J+K)) :=
  U.image (fun i => i.castAdd K)

/-- Select exactly K-|U| of the added empty sets. -/
def emptyCover {J : Nat} (U : Finset (Fin J)) (K : Nat) : Finset (Fin (J+K)) :=
  Finset.univ.image (fun i : Fin (K-U.card) => (i.castLE (Nat.sub_le K U.card)).natAdd J)

def completedCover {J : Nat} (U : Finset (Fin J)) (K : Nat) : Finset (Fin (J+K)) :=
  oldCover U K ∪ emptyCover U K

theorem oldCover_card {J : Nat} (U : Finset (Fin J)) (K : Nat) : (oldCover U K).card = U.card := by
  apply Finset.card_image_of_injective
  intro a b hab
  apply Fin.ext
  exact congrArg (fun i : Fin (J+K) => i.val) hab

theorem emptyCover_card {J : Nat} (U : Finset (Fin J)) (K : Nat) :
    (emptyCover U K).card = K-U.card := by
  unfold emptyCover
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    apply Fin.ext
    have h := congrArg (fun i : Fin (J+K) => i.val) hab
    simp only [Fin.val_natAdd, Fin.val_castLE] at h
    omega

theorem old_empty_disjoint {J : Nat} (U : Finset (Fin J)) (K : Nat) :
    Disjoint (oldCover U K) (emptyCover U K) := by
  apply Finset.disjoint_left.mpr
  intro i hi he
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp he
  have h := congrArg (fun i : Fin (J+K) => i.val) hq
  simp only [Fin.val_natAdd, Fin.val_castLE, Fin.val_castAdd] at h
  have hj := j.isLt
  omega

theorem completedCover_card {J : Nat} (U : Finset (Fin J)) (K : Nat) (hU : U.card ≤ K) :
    (completedCover U K).card = K := by
  rw [completedCover, Finset.card_union_of_disjoint (old_empty_disjoint U K), oldCover_card, emptyCover_card]
  omega

@[simp] theorem completedCover_mem_left {J : Nat} (U : Finset (Fin J)) (K : Nat) (i : Fin J) :
    i.castAdd K ∈ completedCover U K ↔ i ∈ U := by
  have hnot : i.castAdd K ∉ emptyCover U K := by
    intro hi
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hi
    have h := congrArg (fun i : Fin (J+K) => i.val) hq
    simp only [Fin.val_natAdd, Fin.val_castLE, Fin.val_castAdd] at h
    have hi := i.isLt
    omega
  simp only [completedCover, Finset.mem_union, hnot, or_false, oldCover, Finset.mem_image]
  constructor
  · rintro ⟨j,hj,he⟩
    have hji : j=i := by apply Fin.ext; exact congrArg (fun i : Fin (J+K) => i.val) he
    simpa [hji] using hj
  · intro hi
    exact ⟨i,hi,rfl⟩

/-- The chosen extra columns are empty, so exactness of coverage is unchanged. -/
theorem completedCover_exact {J M : Nat} (S : Fin M → Fin J → Int)
    (U : Finset (Fin J)) (hU : ExactCover S U) (K : Nat) :
    ExactCover (padEmptyColumns S K) (completedCover U K) := by
  intro j
  obtain ⟨i, ⟨hi,hS⟩, huniq⟩ := hU j
  refine ⟨i.castAdd K, ⟨(completedCover_mem_left U K i).mpr hi, by simpa using hS⟩, ?_⟩
  intro a
  refine Fin.addCases (fun q => ?_) (fun q => ?_) a
  · intro hq
    have hq' : q ∈ U ∧ S j q=1 := by
      exact ⟨(completedCover_mem_left U K q).mp hq.1, by simpa using hq.2⟩
    exact congrArg (fun i : Fin J => i.castAdd K) (huniq q hq')
  · intro hq
    have hfalse : (0 : Int)=1 := by simpa only [padEmptyColumns_right] using hq.2
    norm_num at hfalse

/-- Project a possibly adversarial cover back to its old, nonempty-column side. -/
def restrictCover {J K : Nat} (V : Finset (Fin (J+K))) : Finset (Fin J) :=
  Finset.univ.filter (fun i => i.castAdd K ∈ V)

@[simp] theorem mem_restrictCover {J K : Nat} (V : Finset (Fin (J+K))) (i : Fin J) :
    i ∈ restrictCover V ↔ i.castAdd K ∈ V := by simp [restrictCover]

theorem restrictCover_card {J K : Nat} (V : Finset (Fin (J+K))) :
    (restrictCover V).card ≤ V.card := by
  apply Finset.card_le_card_of_injOn (fun i => i.castAdd K)
  · intro i hi
    exact (mem_restrictCover V i).mp hi
  · intro i hi j hj he
    apply Fin.ext
    exact congrArg (fun i : Fin (J+K) => i.val) he

theorem restrictCover_covers {J M K : Nat} (S : Fin M → Fin J → Int)
    (V : Finset (Fin (J+K))) (hV : Covers (padEmptyColumns S K) V) :
    Covers S (restrictCover V) := by
  intro j
  obtain ⟨i,hi,hSi⟩ := hV j
  revert hi hSi
  refine Fin.addCases (fun q => ?_) (fun q => ?_) i
  · intro hq hS
    exact ⟨q,(mem_restrictCover V q).mpr hq,by simpa using hS⟩
  · intro _ hq
    simp only [padEmptyColumns_right] at hq
    contradiction

theorem padEmptyColumns_no {J M : Nat} (S : Fin M → Fin J → Int) (K : Nat)
    (hno : CoverGapNo S K) : CoverGapNo (padEmptyColumns S K) K := by
  intro V hV
  exact (hno (restrictCover V) (restrictCover_covers S V hV)).trans (restrictCover_card V)

/-- Explicitly positive input from the published ≤K formulation reaches the
original exact-K finite interface without any strengthening assumption. -/
theorem positive_atMost_to_exact {J M : Nat} (S : Fin M → Fin J → Int)
    (K : Nat) (hK : 0<K) (hKJ : K≤J) (hS : BinaryMatrix S) :
    0<K ∧ J+K≤2*J ∧ BinaryMatrix (padEmptyColumns S K) ∧
      ((∃ U : Finset (Fin J), ExactCover S U ∧ U.card≤K) →
        ∃ V : Finset (Fin (J+K)), ExactCover (padEmptyColumns S K) V ∧ V.card=K) ∧
      (CoverGapNo S K → CoverGapNo (padEmptyColumns S K) K) := by
  refine ⟨hK,by omega,padEmptyColumns_binary S hS K,?_,padEmptyColumns_no S K⟩
  rintro ⟨U,hu,hcard⟩
  exact ⟨completedCover U K,completedCover_exact S U hu K,completedCover_card U K hcard⟩

/-- The published NO side uses a strict lower bound on ordinary covers. -/
def StrictCoverGapNo {J M : Nat} (S : Fin M → Fin J → Int) (K : Nat) : Prop :=
  ∀ U : Finset (Fin J), Covers S U → 32*K < U.card

theorem strictCoverGapNo_to_weak {J M : Nat} (S : Fin M → Fin J → Int) (K : Nat)
    (h : StrictCoverGapNo S K) : CoverGapNo S K := by
  intro U hU
  exact (h U hU).le

/-- The added columns at most double the original combinatorial size. -/
theorem padEmptyColumns_normalization_bound (M J K : Nat) (hKJ : K≤J) :
    max 16 (normalizationCopies M (J+K)^2) ≤
      4 * max 16 (normalizationCopies M J^2) := by
  have hc : normalizationCopies M (J+K) ≤ 2 * normalizationCopies M J := by
    unfold normalizationCopies
    omega
  have hs := Nat.pow_le_pow_left hc 2
  apply max_le
  · have : 16 ≤ max 16 (normalizationCopies M J^2) := le_max_left _ _
    omega
  · calc
      normalizationCopies M (J+K)^2 ≤ (2 * normalizationCopies M J)^2 := hs
      _ = 4 * normalizationCopies M J^2 := by ring
      _ ≤ 4 * max 16 (normalizationCopies M J^2) :=
        Nat.mul_le_mul_left 4 (le_max_right _ _)

/-- A published positive-threshold, at-most-K exact-cover gap instance reaches
all original executable checks. No PCP or computational-hardness premise is
introduced; the statement only verifies the concrete finite transformation. -/
theorem positive_atMost_to_original_checks {J M : Nat} (S : Fin M → Fin J → Int)
    (hS : BinaryMatrix S) (K : Nat) (hK : 0<K) (hKJ : K≤J) :
    let padded := padEmptyColumns S K
    let out := exactCoverSource padded K hK
    let hN := legalIndex_ge_sixteen out.index (exactCoverSource_legal padded K hK)
    let p := generatedSourceParameters out.index hN
    LegalIndex out.index ∧ BinaryMatrix out.matrix ∧
    16 * rationalRank out.matrix ≤ out.index^2 ∧
    out.index ≤ 4 * max 16 (normalizationCopies M J^2) ∧
    ((∃ U : Finset (Fin J), ExactCover S U ∧ U.card≤K) →
      ∃ u : BinaryWord (SourceEncoding.bitLength (out.index^2) 256 p.radius),
        SourceEncoding.sourceVerifier p.radius p.scale out.matrix u = true) ∧
    (StrictCoverGapNo S K → ∀ y : Fin (out.index^2) → Fin 256 → Int,
      finalSourceCheck (z := p.width-2*out.index^2) p out.matrix y = false) := by
  dsimp only
  have h := exactCoverGap32_to_original_checks (padEmptyColumns S K)
    (padEmptyColumns_binary S hS K) K hK
  dsimp only at h
  refine ⟨h.1,h.2.1,h.2.2.1,
    h.2.2.2.1.trans (padEmptyColumns_normalization_bound M J K hKJ),?_,?_⟩
  · rintro ⟨U,hU,hcard⟩
    exact h.2.2.2.2.1 ⟨completedCover U K,completedCover_exact S U hU K,
      completedCover_card U K hcard⟩
  · intro hno
    exact h.2.2.2.2.2 (padEmptyColumns_no S K (strictCoverGapNo_to_weak S K hno))

end NuSeal.SourcePromise
