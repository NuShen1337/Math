import Paper.TreeModel
import Paper.FlipCount
import Paper.TreeInterleave
import Paper.ComponentGrid

open scoped BigOperators

namespace NPOracle

namespace SignedTree

variable {n : Nat} {G : SignedDAG n}

private def vertex (i : Fin n) (j : Fin i.val) : Fin n :=
  ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩

private noncomputable def parents (G : SignedDAG n) (i : Fin n) : Finset (Fin i.val) := by
  classical
  exact Finset.univ.filter fun j => G.pos i j ∨ G.neg i j

private noncomputable def piece (G : SignedDAG n) (i : Fin n) (j : Fin i.val) : Finset (Fin n) := by
  classical
  exact if G.neg i j then insert (vertex i j) (negativeSources G (vertex i j))
    else negativeSources G (vertex i j)

private theorem edge_strict {a b : Fin n} (h : Edge G a b) : a.val < b.val := h.1

private theorem reaches_le {a b : Fin n} (h : Reaches G a b) : a.val ≤ b.val := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (Nat.le_of_lt (edge_strict hstep))

private theorem neg_mem {a b : Fin n} :
    a ∈ negativeSources G b ↔ ∃ w, NegativeEdge G a w ∧ Reaches G w b := by
  classical
  simp [negativeSources]

private theorem reaches_of_mem_neg {a b : Fin n} (h : a ∈ negativeSources G b) :
    Reaches G a b := by
  obtain ⟨w, ⟨hlt, hn⟩, hr⟩ := neg_mem.mp h
  exact hr.head ⟨hlt, Or.inr hn⟩

private theorem neg_source_not_self (i : Fin n) : i ∉ negativeSources G i := by
  intro h
  obtain ⟨_, hn, hr⟩ := neg_mem.mp h
  exact Nat.not_lt_of_ge (reaches_le hr) hn.1

private theorem mem_parents {i : Fin n} {j : Fin i.val} :
    j ∈ parents G i ↔ G.pos i j ∨ G.neg i j := by
  classical
  simp [parents]

private theorem parents_edge {i : Fin n} {j : Fin i.val} (h : j ∈ parents G i) :
    Edge G (vertex i j) i :=
  ⟨j.isLt, mem_parents.mp h⟩

private theorem mem_piece {i : Fin n} {j : Fin i.val} {v : Fin n} :
    v ∈ piece G i j ↔ (G.neg i j ∧ v = vertex i j) ∨ v ∈ negativeSources G (vertex i j) := by
  classical
  by_cases h : G.neg i j <;> simp [piece, h]

private theorem neg_sources_union (i : Fin n) :
    negativeSources G i = (parents G i).biUnion (piece G i) := by
  classical
  ext a
  rw [neg_mem, Finset.mem_biUnion]
  constructor
  · rintro ⟨w, hn, hr⟩
    rcases hr.cases_tail with he | ⟨j, hj, ⟨hji, hs⟩⟩
    · subst w
      let j : Fin i.val := ⟨a.val, hn.1⟩
      have hneg : G.neg i j := hn.2
      exact ⟨j, mem_parents.mpr (Or.inr hneg), mem_piece.mpr (Or.inl ⟨hneg, rfl⟩)⟩
    · let p : Fin i.val := ⟨j.val, hji⟩
      exact ⟨p, mem_parents.mpr hs, mem_piece.mpr (Or.inr (neg_mem.mpr ⟨w, hn, hj⟩))⟩
  · rintro ⟨j, hj, ha⟩
    rcases mem_piece.mp ha with ⟨hn, rfl⟩ | hz
    · exact ⟨i, ⟨j.isLt, hn⟩, .refl⟩
    · obtain ⟨w, hn, hr⟩ := neg_mem.mp hz
      exact ⟨w, hn, hr.tail (parents_edge hj)⟩

private theorem parent_branch_unique (hu : Relator.RightUnique (Edge G)) {i : Fin n}
    {j k : Fin i.val} (hj : j ∈ parents G i) (hk : k ∈ parents G i) {x : Fin n}
    (hx : Reaches G x (vertex i j)) (hy : Reaches G x (vertex i k)) :
    j = k := by
  apply Classical.byContradiction
  intro hne
  have noAncestor (j k : Fin i.val) (hj : j ∈ parents G i) (hne : j ≠ k)
      (h : Reaches G (vertex i j) (vertex i k)) : False := by
    rcases h.cases_head with he | ⟨v, hed, hv⟩
    · have hv := congrArg Fin.val he
      exact hne (Fin.ext hv)
    · have he : v = i := hu hed (parents_edge hj)
      rw [he] at hv
      exact Nat.not_le_of_lt k.isLt (reaches_le hv)
  rcases Relation.ReflTransGen.total_of_right_unique hu hx hy with h | h
  · exact noAncestor j k hj hne h
  · exact noAncestor k j hk (Ne.symm hne) h

private theorem sibling_pieces_disjoint (hu : Relator.RightUnique (Edge G)) (i : Fin n) :
    ((parents G i : Set (Fin i.val))).PairwiseDisjoint (piece G i) := by
  classical
  intro j hj k hk hne
  change Disjoint (piece G i j) (piece G i k)
  rw [Finset.disjoint_left]
  intro x hx hy
  have reaches (p : Fin i.val) (hp : x ∈ piece G i p) : Reaches G x (vertex i p) := by
    rcases mem_piece.mp hp with ⟨_, rfl⟩ | hn
    · exact .refl
    · exact reaches_of_mem_neg hn
  exact hne (parent_branch_unique hu hj hk (reaches j hx) (reaches k hy))

private theorem source_count_recurrence (hu : Relator.RightUnique (Edge G)) (i : Fin n) :
    (negativeSources G i).card = ∑ j ∈ parents G i, (piece G i j).card := by
  rw [neg_sources_union]
  exact Finset.card_biUnion (sibling_pieces_disjoint hu i)

private theorem piece_card {i : Fin n} (j : Fin i.val) :
    (piece G i j).card = (negativeSources G (vertex i j)).card + indicator (G.neg i j) 1 := by
  classical
  by_cases h : G.neg i j
  · rw [piece, ite_eq_left h, Finset.card_insert_of_notMem (neg_source_not_self _), indicator_true h]
  · rw [piece, ite_eq_right h, indicator_false h, Nat.add_zero]

theorem down_count_le_negative_sources (hforest : SingleSignedForest G)
    {k : Nat} (v : Fin (k + 1) → Transcript n) (hchain : TranscriptChain G v) (i : Fin n) :
    downCount (vertexWord v i) ≤ (negativeSources G i).card := by
  classical
  let cost (j : Fin i.val) :=
    indicator (G.pos i j) (downCount (vertexWord v (vertex i j))) +
      indicator (G.neg i j) (upCount (vertexWord v (vertex i j)))
  have hcharge : downCount (vertexWord v i) ≤ ∑ j, cost j := downflip_parent_charge v hchain i
  have hf : ∑ j, cost j = ∑ j ∈ parents G i, cost j := by
    unfold parents
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : G.pos i j ∨ G.neg i j
    · simp [h]
    · have hp : ¬ G.pos i j := fun hp => h (Or.inl hp)
      have hn : ¬ G.neg i j := fun hn => h (Or.inr hn)
      rw [ite_eq_right h]
      simp [cost, indicator_false hp, indicator_false hn]
  rw [hf] at hcharge
  apply hcharge.trans
  rw [source_count_recurrence hforest.uniqueNext]
  apply Finset.sum_le_sum
  intro j hj
  have hb := down_count_le_negative_sources hforest v hchain (vertex i j)
  have hu := up_count_le_down_add_one (vertexWord v (vertex i j))
  rw [piece_card]
  rcases mem_parents.mp hj with hp | hn
  · have hn := hforest.singleSign i j hp
    simpa only [cost, indicator_true hp, indicator_false hn, Nat.add_zero] using hb
  · have hp : ¬ G.pos i j := fun hp => hforest.singleSign i j hp hn
    simp only [cost, indicator_true hn, indicator_false hp, Nat.zero_add]
    omega
termination_by i.val
decreasing_by exact j.isLt

theorem in_tree_alt_upper (hforest : SingleSignedForest G)
    (i : Fin n) {k : Nat} (hr : RankAtLeast G (fun x => x i) (topSystem n) k) :
    k ≤ 2 * (negativeSources G i).card + 1 := by
  have htop : Respects G (topSystem n) := fun _ _ _ _ _ => trivial
  obtain ⟨v, _, ha, hchain, _⟩ := (rank_certificate _ _ _ htop _).mp hr
  have hcount := down_count_le_negative_sources hforest v hchain i
  have hbalance := up_count_le_down_add_one (vertexWord v i)
  have hword := word_changes_eq_counts (vertexWord v i)
  have hf : wordChanges (vertexWord v i) = k := by
    unfold wordChanges
    rw [total_eq_sum]
    simp only [indicator_true (ha _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.mul_one]
    rfl
  omega

private abbrev ParentIndex (G : SignedDAG n) (i : Fin n) := ↥(parents G i)

private theorem table_equal_on_parents {F H : System n} (hF : Respects G F) (i : Fin n)
    (hrow : F i = H i) (p q : History i)
    (he : ∀ j ∈ parents G i, p j = q j) :
    F i p ↔ H i q := by
  rw [← hrow]
  constructor
  · apply hF i p q
    intro j
    exact ⟨fun hp ht => (he j (mem_parents.mpr (Or.inl hp))) ▸ ht,
      fun hn ht => (he j (mem_parents.mpr (Or.inr hn))).symm ▸ ht⟩
  · apply hF i q p
    intro j
    exact ⟨fun hp ht => (he j (mem_parents.mpr (Or.inl hp))).symm ▸ ht,
      fun hn ht => (he j (mem_parents.mpr (Or.inr hn))) ▸ ht⟩

private theorem run_cone_equal {F H : System n} (hF : Respects G F)
    (root : Fin n) (hrows : ∀ j, Reaches G j root → F j = H j)
    (j : Fin n) (hj : Reaches G j root) : run F j = run H j := by
  apply Bool.eq_iff_iff.mpr
  rw [run_spec, run_spec]
  apply table_equal_on_parents hF j (hrows j hj)
  intro p hp
  exact run_cone_equal hF root hrows (vertex j p) (hj.head (parents_edge hp))
termination_by j.val
decreasing_by exact p.isLt

private noncomputable def overlay {i : Fin n}
    (F : ParentIndex G i → System n) (gate : History i → Prop) : System n := by
  classical
  exact fun j p => if h : j = i then gate (h ▸ p) else
    if h : ∃ k : ParentIndex G i, Reaches G j (vertex i k.val) then F (Classical.choose h) j p
    else False

private theorem overlay_root {i : Fin n} (F : ParentIndex G i → System n) (gate : History i → Prop) :
    overlay F gate i = gate := by
  classical
  funext p
  rw [overlay, dite_eq_left rfl]

private theorem overlay_child (hu : Relator.RightUnique (Edge G)) {i : Fin n}
    (F : ParentIndex G i → System n) (gate : History i → Prop)
    (k : ParentIndex G i) (j : Fin n) (h : Reaches G j (vertex i k.val)) :
    overlay F gate j = F k j := by
  classical
  funext p
  have hne : j ≠ i := fun he => by
    have hle := reaches_le h
    rw [he] at hle
    exact (Nat.not_le_of_lt k.val.isLt hle).elim
  have hex : ∃ l : ParentIndex G i, Reaches G j (vertex i l.val) := ⟨k, h⟩
  rw [overlay, dite_eq_right hne, dite_eq_left hex]
  have he : Classical.choose hex = k :=
    Subtype.ext (parent_branch_unique hu (Classical.choose hex).property k.property (Classical.choose_spec hex) h)
  rw [he]

private theorem overlay_respects {i : Fin n} {F : ParentIndex G i → System n}
    {gate : History i → Prop} (hF : ∀ k, Respects G (F k))
    (hgate : ∀ p q, LocalLE G i p q → gate p → gate q) :
    Respects G (overlay F gate) := by
  classical
  intro j p q hpq h
  by_cases hj : j = i
  · subst j
    rw [overlay_root] at h ⊢
    exact hgate _ _ hpq h
  · by_cases hex : ∃ k : ParentIndex G i, Reaches G j (vertex i k.val)
    · unfold overlay at h ⊢
      rw [dite_eq_right hj, dite_eq_left hex] at h ⊢
      exact hF _ _ _ _ hpq h
    · unfold overlay at h
      rw [dite_eq_right hj, dite_eq_right hex] at h
      exact h.elim

private theorem overlay_below {i : Fin n} {F H : ParentIndex G i → System n} {f g : History i → Prop}
    (h : ∀ k, Below (F k) (H k)) (hroot : ∀ p, f p → g p) :
    Below (overlay F f) (overlay H g) := by
  classical
  intro j p hp
  by_cases hj : j = i
  · subst j
    rw [overlay_root] at hp ⊢
    exact hroot _ hp
  · by_cases hex : ∃ k : ParentIndex G i, Reaches G j (vertex i k.val)
    · unfold overlay at hp ⊢
      rw [dite_eq_right hj, dite_eq_left hex] at hp ⊢
      exact h _ _ _ hp
    · unfold overlay at hp
      rw [dite_eq_right hj, dite_eq_right hex] at hp
      exact hp.elim

private noncomputable def negativeIndex {i : Fin n} (j : ParentIndex G i) : Bool :=
  @decide (G.neg i j.val) (Classical.propDecidable _)

private def rootGate {i : Fin n}
    (s : TreeInterleave.State (ParentIndex G i)) (p : History i) : Prop :=
  s.enabled = true ∧ ∀ j ∈ s.requires, Bool.xor (p j.val) (negativeIndex j) = true

private theorem gate_respects {i : Fin n} (s : TreeInterleave.State (ParentIndex G i))
    (p q : History i) (hle : LocalLE G i p q) (hp : rootGate s p) : rootGate s q := by
  refine ⟨hp.1, ?_⟩
  intro j hj
  have hx := hp.2 j hj
  by_cases hn : G.neg i j.val
  · have hneg : negativeIndex j = true := @decide_eq_true _ (Classical.propDecidable _) hn
    rw [hneg] at hx ⊢
    have hfalse : p j.val = false := by simpa using hx
    have hq : q j.val = false := by
      cases h : q j.val
      · rfl
      · exact Bool.noConfusion (hfalse.symm.trans ((hle j.val).2 hn h))
    simp [hq]
  · have hneg : negativeIndex j = false := @decide_eq_false _ (Classical.propDecidable _) hn
    rw [hneg] at hx ⊢
    have hpos := (mem_parents.mp j.property).resolve_right hn
    simpa using (hle j.val).1 hpos (by simpa using hx)

private theorem neg_count_sum (hforest : SingleSignedForest G) (i : Fin n) :
    (negativeSources G i).card =
      ∑ j : ParentIndex G i, ((negativeSources G (vertex i j.val)).card + bitValue (negativeIndex j)) := by
  classical
  let val (j : Fin i.val) := (negativeSources G (vertex i j)).card +
    indicator (G.neg i j) 1
  calc
    _ = ∑ j ∈ parents G i, (piece G i j).card := source_count_recurrence hforest.uniqueNext i
    _ = ∑ j ∈ parents G i, val j := Finset.sum_congr rfl fun j _ => piece_card j
    _ = ∑ j : ParentIndex G i, val j.val := (Finset.sum_coe_sort (parents G i) val).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      unfold val bitValue negativeIndex
      by_cases hj : G.neg i j.val <;> simp [indicator, hj]

/-- The local conjunction schedule attains the negative-edge upper bound
at every vertex of the signed forest. -/
theorem in_tree_alt_exact (hforest : SingleSignedForest G) (i : Fin n) :
    IsRank G (fun x => x i) (topSystem n) (2 * (negativeSources G i).card + 1) := by
  classical
  let P := ParentIndex G i
  let d (j : P) := (negativeSources G (vertex i j.val)).card
  have subRank (j : P) : IsRank G (fun x => x (vertex i j.val)) (topSystem n)
      (TreeInterleave.cap d j) := in_tree_alt_exact hforest (vertex i j.val)
  obtain ⟨realize, hzero, hmono, hvalue⟩ := ComponentGrid.realize_coordinates
    (G := fun _ : P => G) (fun j => vertex i j.val) (TreeInterleave.cap d) subRank
  let child (s : TreeInterleave.State P) (j : P) :=
    realize j ⟨min (s.cursor j) (TreeInterleave.cap d j), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let tables (s : TreeInterleave.State P) : System n :=
    overlay (G := G) (i := i) (fun j => (child s j).table) (rootGate (i := i) s)
  let build (s : TreeInterleave.State P) : CompatibleSystem G :=
    ⟨tables s,
      overlay_respects (fun j => (child s j).valid) (gate_respects s)⟩
  have hbuild (x y : TreeInterleave.State P) (h : TreeInterleave.Below x y) :
      Below (build x).table (build y).table := by
    change Below (tables x) (tables y)
    dsimp only [tables]
    apply overlay_below
    · intro j
      apply hmono
      exact min_le_min (h.1 j) le_rfl
    · intro p hp
      exact ⟨h.2.1 hp.1, fun j hj => hp.2 j (h.2.2 hj)⟩
  have hbuild_out (s : TreeInterleave.State P) :
      run (build s).table i = TreeInterleave.output negativeIndex d s := by
    have hb (j : P) : history (run (build s).table) i j.val =
        (min (s.cursor j) (TreeInterleave.cap d j) % 2 == 1) := by
      change run (build s).table (vertex i j.val) = _
      have he := run_cone_equal (F := tables s) (H := (child s j).table)
        (build s).valid (vertex i j.val)
        (fun v hv => overlay_child hforest.uniqueNext (fun l => (child s l).table)
          (rootGate s) j v hv) (vertex i j.val) .refl
      exact he.trans (hvalue j _)
    apply Bool.eq_iff_iff.mpr
    rw [run_spec]
    change tables s i (history (run (build s).table) i) ↔ _
    unfold tables
    rw [overlay_root]
    unfold rootGate TreeInterleave.output TreeInterleave.rootLiteral
    simp only [Bool.and_eq_true, decide_eq_true_eq, hb]
  have hbottom : (build TreeInterleave.start).table = bottomSystem n := by
    have hchild (j : P) : child TreeInterleave.start j = componentBottom (fun _ : P => G) j := by
      have he : (⟨min ((TreeInterleave.start : TreeInterleave.State P).cursor j) (TreeInterleave.cap d j),
        Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (TreeInterleave.cap d j + 1)) = 0 := by
        apply Fin.ext
        simp [TreeInterleave.start]
      unfold child
      rw [he, hzero]
    funext j p
    change tables TreeInterleave.start j p = False
    unfold tables
    by_cases hj : j = i
    · subst j
      rw [overlay_root]
      simp [rootGate, TreeInterleave.start]
    · unfold overlay
      rw [dite_eq_right hj]
      split
      · rename_i hex
        change (child TreeInterleave.start (Classical.choose hex)).table j p = False
        rw [hchild]
        rfl
      · rfl
  obtain ⟨_, hp⟩ := TreeInterleave.in_tree_interleaving negativeIndex d
  rw [← neg_count_sum hforest i] at hp
  have hc := hp.push build (fun x y => Below x.table y.table) (fun s => run s.table i) hbuild hbuild_out
  obtain ⟨s, hs, hchain, hflip, _, _⟩ := hc.alternating (fun _ _ _ h => h)
    (fun _ _ _ h₁ h₂ j p h => h₂ j p (h₁ j p h))
  refine ⟨⟨fun k => (s k).table, fun k => run (s k).table, ?_, hflip, hchain,
    fun k => ⟨(s k).valid, fun _ _ _ => trivial, run_spec _⟩⟩, fun _ h => in_tree_alt_upper hforest i h⟩
  change run (s 0).table = zeroTranscript n
  rw [hs, hbottom, run_bottom]
termination_by i.val
decreasing_by exact j.val.isLt

end SignedTree

end NPOracle
