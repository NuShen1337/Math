import Theoretical.Rank.RankRealization

namespace NPOracle

noncomputable def canonicalRank {n : Nat} {G : SignedDAG n} (g : Transcript n → Bool)
    (s : CompatibleSystem G) : Nat := Classical.choose (rank_exists G g s.table s.valid)

theorem canonicalRank_spec {n : Nat} {G : SignedDAG n} (g : Transcript n → Bool)
    (s : CompatibleSystem G) : IsRank G g s.table (canonicalRank g s) :=
  Classical.choose_spec (rank_exists G g s.table s.valid)

theorem canonicalRank_monotone {n : Nat} {G : SignedDAG n} (g : Transcript n → Bool)
    (x y : CompatibleSystem G) (h : Below x.table y.table) :
    canonicalRank g x ≤ canonicalRank g y :=
  (canonicalRank_spec g y).2 _ (rank_monotone h (canonicalRank_spec g x).1)

noncomputable def systemThreshold {n : Nat} {G : SignedDAG n} (g : Transcript n → Bool)
    (cut : Nat) (s : CompatibleSystem G) : Bool := decide (cut ≤ canonicalRank g s)

theorem systemThreshold_monotone {n : Nat} {G : SignedDAG n} (g : Transcript n → Bool)
    (cut : Nat) : MonoSystemQuery (systemThreshold (G := G) g cut) := by
  intro x y h hx
  exact decide_eq_true (Nat.le_trans (of_decide_eq_true hx) (canonicalRank_monotone g x y h))

/-- Every monotone bit oracle on a finite chain is a single cut, with the
length of the chain used for an oracle that is constantly false. -/
theorem monotone_chain_cut {a : Nat} (f : Fin a → Bool)
    (hm : ∀ i j, i ≤ j → f i = true → f j = true) :
    ∃ cut ≤ a, ∀ i : Fin a, f i = decide (cut ≤ i.val) := by
  let ys := (List.finRange a).filter f
  cases hc : ys.min? with
  | none =>
    have hz : ys = [] := List.min?_eq_none_iff.mp hc
    refine ⟨a, Nat.le_refl _, fun i => ?_⟩
    have hf : f i = false := by
      cases hi : f i
      · rfl
      · have hmem : i ∈ ys := List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩
        simp [hz] at hmem
    simp [hf, Nat.not_le_of_lt i.isLt]
  | some j =>
    obtain ⟨hj, hleast⟩ := List.min?_eq_some_iff.mp hc
    refine ⟨j.val, Nat.le_of_lt j.isLt, fun i => ?_⟩
    by_cases hji : j.val ≤ i.val
    · have hf := hm j i hji (List.mem_filter.mp hj).2
      simp [hji, hf]
    · have hf : f i = false := by
        cases hi : f i
        · rfl
        · exact (hji (hleast i (List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩))).elim
      simp [hji, hf]

theorem ordered_rank_query_maps {n : Nat} {a : Nat} (G : SignedDAG n)
    (g : Transcript n → Bool) (hA : IsRank G g (topSystem n) a) :
    ∃ states : Fin (a + 1) → CompatibleSystem G,
      (∀ i j, i ≤ j → Below (states i).table (states j).table) ∧
      (∀ i, canonicalRank g (states i) = i.val) ∧
      (∀ query, MonoSystemQuery query → ∃ cut ≤ a + 1,
        ∀ i, query (states i) = decide (cut ≤ i.val)) ∧
      (∀ s : CompatibleSystem G, canonicalRank g s ≤ a ∧
        g (run s.table) = Bool.xor (g (zeroTranscript n)) (canonicalRank g s % 2 == 1)) := by
  obtain ⟨Fs, hchain, hstates⟩ := rank_levels hA
  let states (i : Fin (a + 1)) : CompatibleSystem G := ⟨Fs i, (hstates i).1⟩
  refine ⟨states, hchain, ?_, ?_, ?_⟩
  · intro i
    have hcanonical := canonicalRank_spec g (states i)
    have hi := (hstates i).2.2
    exact Nat.le_antisymm (hi.2 _ hcanonical.1) (hcanonical.2 _ hi.1)
  · intro query hq
    exact monotone_chain_cut (fun i => query (states i))
      (fun i j hij => hq (states i) (states j) (hchain i j hij))
  · intro s
    have hj := canonicalRank_spec g s
    refine ⟨hA.2 _ (rank_monotone (fun _ _ _ => trivial) hj.1), rank_output s.valid hj⟩

def yesCount (word : List Bool) : Nat := word.count true

theorem yesCount_compare {α : Type} (qs : List (α → Bool)) (x y : α)
    (h : ∀ q ∈ qs, q x = true → q y = true) :
    yesCount (qs.map (· x)) ≤ yesCount (qs.map (· y)) ∧
      (yesCount (qs.map (· x)) = yesCount (qs.map (· y)) → qs.map (· x) = qs.map (· y)) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hm := h q List.mem_cons_self
    obtain ⟨hmono, hsame⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    cases hx : q x <;> cases hy : q y
    · simp [yesCount, hx, hy] at hmono hsame ⊢
      exact ⟨hmono, hsame⟩
    · have hstrict :
        yesCount ((q :: qs).map (· x)) < yesCount ((q :: qs).map (· y)) := by
          simp [yesCount, hx, hy] at hmono ⊢
          omega
      exact ⟨Nat.le_of_lt hstrict, fun h => (Nat.ne_of_lt hstrict h).elim⟩
    · rw [hx, hy] at hm
      contradiction
    · simp [yesCount, hx, hy] at hmono hsame ⊢
      exact ⟨by omega, fun he => hsame (by omega)⟩

/-- Batch answer words along a chain are indexed by the number of YES bits.
Each response class is a consecutive interval, and there are at most k+1 classes. -/
theorem monotone_batch_codes {a : Nat} (qs : List (Fin a → Bool))
    (hm : ∀ q ∈ qs, ∀ i j, i ≤ j → q i = true → q j = true) :
    ∃ encode : Fin a → Fin (qs.length + 1),
      (∀ i j, i ≤ j → encode i ≤ encode j) ∧
      (∀ i j, encode i = encode j ↔ qs.map (· i) = qs.map (· j)) := by
  let answers (i : Fin a) := qs.map (· i)
  let code (i : Fin a) : Fin (qs.length + 1) :=
    ⟨yesCount (answers i), by
      have hb := List.count_le_length (a := true) (l := answers i)
      have hl : (answers i).length = qs.length := by simp [answers]
      unfold yesCount
      omega⟩
  refine ⟨code, fun i j hij => (yesCount_compare qs i j (fun q hq => hm q hq i j hij)).1, ?_⟩
  intro i j
  constructor
  · intro he
    have hcounts : yesCount (answers i) = yesCount (answers j) := congrArg Fin.val he
    by_cases hij : i ≤ j
    · exact (yesCount_compare qs i j (fun q hq => hm q hq i j hij)).2 hcounts
    · have hji : j ≤ i := by omega
      exact ((yesCount_compare qs j i (fun q hq => hm q hq j i hji)).2 hcounts.symm).symm
  · intro he
    exact Fin.ext (congrArg yesCount he)

end NPOracle
