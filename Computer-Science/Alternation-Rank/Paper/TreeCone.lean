import Paper.TreeStructure

namespace NPOracle

namespace SignedTree

variable {n : Nat} {G : SignedDAG n}

private noncomputable def keepCone (G : SignedDAG n) (root : Fin n) (x : Transcript n) :
    Transcript n := fun i => @ite Bool (Reaches G i root) (Classical.propDecidable _) (x i) false

private theorem keep_value {root v : Fin n} (h : Reaches G v root) (x : Transcript n) :
    keepCone G root x v = x v := by simp [keepCone, h]

private theorem zero_outside {root v : Fin n} (h : ¬ Reaches G v root) (x : Transcript n) :
    keepCone G root x v = false := by simp [keepCone, h]

private theorem same_local_on_cone {root i : Fin n} (h : Reaches G i root) (p q : History i) :
    LocalLE G i p q ↔ LocalLE (ancestorGraph G root) i p q := by
  constructor
  · intro hle j
    exact ⟨fun hp => (hle j).1 hp.2, fun hn => (hle j).2 hn.2⟩
  · intro hle j
    exact ⟨fun hp => (hle j).1 ⟨h, hp⟩, fun hn => (hle j).2 ⟨h, hn⟩⟩

private theorem same_local_after_keep {root i : Fin n} (h : Reaches G i root) (x y : Transcript n) :
    LocalLE G i (history (keepCone G root x) i) (history (keepCone G root y) i) ↔
      LocalLE G i (history x i) (history y i) := by
  have he (j : Fin i.val) (hs : G.pos i j ∨ G.neg i j) (x : Transcript n) :
      history (keepCone G root x) i j = history x i j :=
    keep_value (h.head ⟨j.isLt, hs⟩) x
  constructor
  · intro hl j
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · simpa only [he j (Or.inl hp)] using (hl j).1 hp
    · simpa only [he j (Or.inr hn)] using (hl j).2 hn
  · intro hl j
    refine ⟨fun hp => ?_, fun hn => ?_⟩
    · simpa only [he j (Or.inl hp)] using (hl j).1 hp
    · simpa only [he j (Or.inr hn)] using (hl j).2 hn

private theorem keep_compatible {x y : Transcript n} (root : Fin n)
    (h : Compatible G x y) : Compatible (ancestorGraph G root) (keepCone G root x) (keepCone G root y) := by
  intro i hi hp
  by_cases hr : Reaches G i root
  · rw [keep_value hr] at hi ⊢
    exact h i hi ((same_local_after_keep hr x y).mp ((same_local_on_cone hr _ _).mpr hp))
  · rw [zero_outside hr] at hi
    cases hi

private theorem keep_compatible_reverse {x y : Transcript n} (root : Fin n)
    (h : Compatible (ancestorGraph G root) x y) :
    Compatible G (keepCone G root x) (keepCone G root y) := by
  intro i hi hp
  by_cases hr : Reaches G i root
  · rw [keep_value hr] at hi ⊢
    exact h i hi ((same_local_on_cone hr _ _).mp ((same_local_after_keep hr x y).mp hp))
  · rw [zero_outside hr] at hi
    cases hi

theorem ancestor_graph_rank_transfer (root : Fin n) (k : Nat) :
    RankAtLeast (ancestorGraph G root) (fun x => x root) (topSystem n) k ↔
      RankAtLeast G (fun x => x root) (topSystem n) k := by
  have transfer (A B : SignedDAG n)
      (h : ∀ x y, Compatible A x y → Compatible B (keepCone G root x) (keepCone G root y))
      (hr : RankAtLeast A (fun x => x root) (topSystem n) k) :
      RankAtLeast B (fun x => x root) (topSystem n) k := by
    have topA : Respects A (topSystem n) := fun _ _ _ _ _ => trivial
    have topB : Respects B (topSystem n) := fun _ _ _ _ _ => trivial
    obtain ⟨v, hz, hf, hc, _⟩ := (rank_certificate _ _ _ topA _).mp hr
    apply (rank_certificate _ _ _ topB _).mpr
    refine ⟨fun j => keepCone G root (v j), ?_, ?_,
      fun p q hpq => h _ _ (hc _ _ hpq), fun _ _ _ _ => trivial⟩
    · change keepCone G root (v 0) = zeroTranscript n
      rw [hz]
      funext i
      by_cases hi : Reaches G i root <;> simp [keepCone, hi, zeroTranscript]
    · intro j
      have hr : Reaches G root root := .refl
      simpa only [keep_value hr] using hf j
  exact ⟨transfer _ _ (fun _ _ h => keep_compatible_reverse root h),
    transfer _ _ (fun _ _ h => keep_compatible root h)⟩

private theorem cone_reaches (root : Fin n) {x : Fin n} :
    Reaches (ancestorGraph G root) x root ↔ Reaches G x root := by
  constructor
  · intro h
    have forget (j : Fin n) (h : Reaches (ancestorGraph G root) x j) : Reaches G x j := by
      induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        obtain ⟨h, hp | hn⟩ := hstep
        · exact ih.tail ⟨h, Or.inl hp.2⟩
        · exact ih.tail ⟨h, Or.inr hn.2⟩
    exact forget root h
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head a b he ht ih =>
      obtain ⟨h, hp | hn⟩ := he
      · exact ih.head ⟨h, Or.inl ⟨ht, hp⟩⟩
      · exact ih.head ⟨h, Or.inr ⟨ht, hn⟩⟩

theorem ancestor_graph_preserves_negative_sources (root : Fin n) :
    negativeSources (ancestorGraph G root) root = negativeSources G root := by
  classical
  ext j
  simp only [negativeSources, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, ⟨h, _, hn⟩, hr⟩
    exact ⟨i, ⟨h, hn⟩, (cone_reaches root).mp hr⟩
  · rintro ⟨i, ⟨h, hn⟩, hr⟩
    exact ⟨i, ⟨h, hr, hn⟩, (cone_reaches root).mpr hr⟩

/-- A5 requires the single-signed in-tree conditions only inside the output's
ancestor cone. There is no restriction on the rest of the graph. -/
theorem ancestor_tree_alt_exact (root : Fin n)
    (h : SingleSignedForest (ancestorGraph G root)) :
    IsRank G (fun x => x root) (topSystem n) (2 * (negativeSources G root).card + 1) := by
  have hr := in_tree_alt_exact h root
  rw [ancestor_graph_preserves_negative_sources] at hr
  exact ⟨(ancestor_graph_rank_transfer root _).mp hr.1,
    fun k hk => hr.2 k ((ancestor_graph_rank_transfer root k).mpr hk)⟩

theorem negative_sources_count_edges (root : Fin n)
    (h : SingleSignedForest (ancestorGraph G root)) :
    (negativeSources G root).card = (negativeEdges G root).card := by
  classical
  have heq : (negativeEdges G root).image Prod.fst = negativeSources G root := by
    ext j
    simp only [negativeEdges, negativeSources, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j', i⟩, hn, rfl⟩
      exact ⟨i, hn⟩
    · rintro ⟨i, hi⟩
      exact ⟨(j, i), hi, rfl⟩
  rw [← heq]
  apply Finset.card_image_of_injOn
  intro a ha b hb eqSource
  have h₁ := (Finset.mem_filter.mp ha).2
  have h₂ := (Finset.mem_filter.mp hb).2
  obtain ⟨⟨hlt₁, hn₁⟩, hr₁⟩ := h₁
  obtain ⟨⟨hlt₂, hn₂⟩, hr₂⟩ := h₂
  have e₁ : Edge (ancestorGraph G root) a.1 a.2 := ⟨hlt₁, Or.inr ⟨hr₁, hn₁⟩⟩
  have e₂ : Edge (ancestorGraph G root) a.1 b.2 := eqSource.symm ▸
    (show Edge (ancestorGraph G root) b.1 b.2 from ⟨hlt₂, Or.inr ⟨hr₂, hn₂⟩⟩)
  exact Prod.ext eqSource (h.uniqueNext e₁ e₂)

theorem in_tree_alt_eq_twice_negative_add_one (root : Fin n)
    (h : SingleSignedForest (ancestorGraph G root)) :
    IsRank G (fun x => x root) (topSystem n) (2 * (negativeEdges G root).card + 1) := by
  simpa only [negative_sources_count_edges root h] using ancestor_tree_alt_exact root h

end SignedTree

end NPOracle
