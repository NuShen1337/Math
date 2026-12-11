import Paper.ComponentLayoutModel
import Paper.ComponentGrid

namespace NPOracle

namespace ComponentLayout

variable {I : Type} {n : I → Nat} {N : Nat}
variable (L : ComponentLayout I n N) (G : ∀ i, SignedDAG (n i))

@[simp] theorem project_assemble (x : ∀ i, Transcript (n i)) (i : I) :
    L.project (L.assemble x) i = x i := by
  funext j
  unfold project assemble
  rw [L.place.symm_apply_apply (⟨i, j⟩ : Σ i, Fin (n i))]

private theorem placed_edge (signed : ∀ i (j : Fin (n i)), Fin j.val → Prop)
    (i : I) (j : Fin (n i)) (p : Fin (L.place ⟨i, j⟩).val) :
    L.edge signed (L.place ⟨i, j⟩) p ↔ ∃ u, L.argument i j u = p ∧ signed i j u := by
  unfold edge
  dsimp only
  rw [L.place.symm_apply_apply (⟨i, j⟩ : Σ i, Fin (n i))]
  exact exists_congr fun _ => and_congr_left' Fin.ext_iff.symm

private theorem local_compare (x y : Transcript N) (i : I) (j : Fin (n i)) :
    LocalLE (L.graph G) (L.place ⟨i, j⟩) (history x (L.place ⟨i, j⟩))
      (history y (L.place ⟨i, j⟩)) ↔
    LocalLE (G i) j (history (L.project x i) j) (history (L.project y i) j) := by
  constructor
  · intro h u
    refine ⟨fun hs hx => (h (L.argument i j u)).1 ?_ hx,
      fun hs hy => (h (L.argument i j u)).2 ?_ hy⟩
    · exact (L.placed_edge (fun i => (G i).pos) ..).mpr ⟨u, rfl, hs⟩
    · exact (L.placed_edge (fun i => (G i).neg) ..).mpr ⟨u, rfl, hs⟩
  · intro h p
    constructor
    · intro hp hx
      obtain ⟨u, rfl, hu⟩ := (L.placed_edge (fun i => (G i).pos) ..).mp hp
      exact (h u).1 hu hx
    · intro hp hy
      obtain ⟨u, rfl, hu⟩ := (L.placed_edge (fun i => (G i).neg) ..).mp hp
      exact (h u).2 hu hy

theorem compatible_iff_components (x y : Transcript N) :
    Compatible (L.graph G) x y ↔ ∀ i, Compatible (G i) (L.project x i) (L.project y i) := by
  constructor
  · intro h i j hj hl
    exact h _ hj ((L.local_compare G x y i j).mpr hl)
  · intro h v
    obtain ⟨⟨i, j⟩, rfl⟩ := L.place.surjective v
    intro hj hl
    exact h i j hj ((L.local_compare G x y i j).mp hl)

private theorem bottom_chain {m k : Nat} (H : SignedDAG m) (v : Fin (k + 1) → Transcript m)
    (hzero : v 0 = zeroTranscript m) (hchain : TranscriptChain H v) :
    ∃ s : Fin (k + 1) → CompatibleSystem H, (s 0).table = bottomSystem m ∧
      (∀ i j, i ≤ j → Below (s i).table (s j).table) ∧ ∀ i, run (s i).table = v i := by
  have htop : Respects H (topSystem m) := fun _ _ _ _ _ => trivial
  obtain ⟨F, hF, hrun⟩ := (chain_iff H (topSystem m) htop).mpr
    ⟨hchain, fun _ _ _ _ => trivial⟩
  let s (i : Fin (k + 1)) : CompatibleSystem H :=
    if i = 0 then ⟨bottomSystem m, bottom_respects⟩ else ⟨F i, (hrun i).1⟩
  refine ⟨s, by simp [s], ?_, ?_⟩
  · intro i j hij
    by_cases hi : i = 0
    · simp [s, hi, below_from_bottom]
    · have hj : j ≠ 0 := by
        intro hj
        apply hi
        rw [hj] at hij
        exact Fin.ext (Nat.eq_zero_of_le_zero hij)
      simpa only [s, ite_eq_right hi, ite_eq_right hj] using hF i j hij
  · intro i
    by_cases hi : i = 0
    · subst i
      simp [s, run_bottom, hzero]
    · simpa only [s, ite_eq_right hi] using runs_unique (run_spec (F i)) (hrun i).2.2

theorem rank_at_least_iff_product (vertex : ∀ i, Fin (n i)) (g : (I → Bool) → Bool) (k : Nat) :
    RankAtLeast (L.graph G) (L.output vertex g) (topSystem N) k ↔ ComponentRankAtLeast G vertex g k := by
  classical
  have htop : Respects (L.graph G) (topSystem N) := fun _ _ _ _ _ => trivial
  rw [rank_certificate _ _ _ htop]
  constructor
  · rintro ⟨v, hv0, hflip, hchain, _⟩
    have local_chain (i : I) : TranscriptChain (G i) (fun j => L.project (v j) i) :=
      fun p q hpq => (L.compatible_iff_components G _ _).mp (hchain _ _ hpq) i
    have chosen (i : I) := bottom_chain (G i) (fun j => L.project (v j) i)
      (by rw [hv0]; rfl) (local_chain i)
    let states (j : Fin (k + 1)) : ComponentState G := fun i => Classical.choose (chosen i) j
    have hs (j : Fin (k + 1)) (i : I) := (Classical.choose_spec (chosen i)).2.2 j
    refine ⟨states, ?_, fun p q hpq i => (Classical.choose_spec (chosen i)).2.1 p q hpq, ?_⟩
    · funext i
      cases h : states 0 i
      have he := (Classical.choose_spec (chosen i)).1
      change (states 0 i).table = bottomSystem (n i) at he
      rw [h] at he
      cases he
      rfl
    · have ho (j : Fin (k + 1)) :
          componentOutput vertex g (states j) = L.output vertex g (v j) := by
        unfold output componentOutput
        congr 1
        funext i
        exact congrFun (hs j i) (vertex i)
      intro j
      rw [ho, ho]
      exact hflip j
  · rintro ⟨s, hzero, hchain, hflip⟩
    let v (j : Fin (k + 1)) := L.assemble (fun i => run (s j i).table)
    have ho (j : Fin (k + 1)) : L.output vertex g (v j) = componentOutput vertex g (s j) := by
      unfold output componentOutput
      simp [v]
    refine ⟨v, ?_, ?_, ?_, fun _ _ _ _ => trivial⟩
    · rw [show v 0 = L.assemble (fun i => run (s 0 i).table) from rfl, hzero]
      rw [show (fun i => run (componentBottom G i).table) = (fun i => zeroTranscript (n i)) from
        funext fun _ => run_bottom]
      rfl
    · intro j
      rw [ho, ho]
      exact hflip j
    · intro p q hpq
      apply (L.compatible_iff_components G _ _).mpr
      intro i
      simp only [v, L.project_assemble]
      intro j hj hl
      exact (run_spec (s q i).table j).mpr ((s q i).valid j _ _ hl
        (hchain p q (Nat.le_of_lt hpq) i j _ ((run_spec (s p i).table j).mp hj)))

theorem disjoint_graph_grid_formula [Fintype I] [DecidableEq I]
    (vertex : ∀ i, Fin (n i)) (g : (I → Bool) → Bool) (budget : I → Nat)
    (hbudget : ∀ i, IsRank (G i) (fun x => x (vertex i)) (topSystem (n i)) (budget i)) (k : Nat) :
    IsRank (L.graph G) (L.output vertex g) (topSystem N) k ↔ ComponentGrid.IsGridValue g budget k := by
  have he (l : Nat) := L.rank_at_least_iff_product G vertex g l
  refine Iff.trans ?_ (ComponentGrid.independent_components_alt_eq_grid_dp vertex g budget hbudget k)
  constructor
  · intro h
    exact ⟨(he k).mp h.1, fun l hl => h.2 _ ((he l).mpr hl)⟩
  · intro h
    exact ⟨(he k).mpr h.1, fun l hl => h.2 _ ((he l).mp hl)⟩

end ComponentLayout

end NPOracle
