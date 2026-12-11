import Paper.ComponentGridValue
import Theoretical.Rank.RankQueries
import Paper.ActivationValue

namespace NPOracle

namespace ComponentGrid

variable {I : Type}
variable {n : I → Nat} {G : ∀ i, SignedDAG (n i)}

private noncomputable def coordinates (vertex : ∀ i, Fin (n i)) (s : ComponentState G) : Point I :=
  fun i => canonicalRank (fun x => x (vertex i)) (s i)

private theorem coordinates_output (vertex : ∀ i, Fin (n i)) (g : (I → Bool) → Bool)
    (s : ComponentState G) : componentOutput vertex g s = parity g (coordinates vertex s) := by
  unfold componentOutput parity
  congr 1
  funext i
  have hi := rank_output (s i).valid (canonicalRank_spec (fun x => x (vertex i)) (s i))
  simpa [zeroTranscript, coordinates] using hi

private theorem coordinates_mono (vertex : ∀ i, Fin (n i)) {s t : ComponentState G}
    (h : componentBelow s t) : coordinates vertex s ≤ coordinates vertex t :=
  fun i => canonicalRank_monotone _ (s i) (t i) (h i)

private theorem coordinate_bound (vertex : ∀ i, Fin (n i))
    (budget : I → Nat) (hbudget : ∀ i, IsRank (G i) (fun x => x (vertex i)) (topSystem (n i)) (budget i))
    (s : ComponentState G) : coordinates vertex s ≤ budget := fun i =>
  (hbudget i).2 _ (rank_monotone (fun _ _ _ => trivial) (canonicalRank_spec _ (s i)).1)

theorem realize_coordinates (vertex : ∀ i, Fin (n i))
    (budget : I → Nat) (hbudget : ∀ i, IsRank (G i) (fun x => x (vertex i)) (topSystem (n i)) (budget i)) :
    ∃ realize : ∀ i, Fin (budget i + 1) → CompatibleSystem (G i),
      (∀ i, realize i 0 = componentBottom G i) ∧
      (∀ i p q, p ≤ q → Below (realize i p).table (realize i q).table) ∧
      ∀ i j, run (realize i j).table (vertex i) = (j.val % 2 == 1) := by
  classical
  have hw (i : I) := ordered_rank_query_maps (G i) (fun x => x (vertex i)) (hbudget i)
  let state (i : I) := Classical.choose (hw i)
  have spec (i : I) := Classical.choose_spec (hw i)
  let realize (i : I) (p : Fin (budget i + 1)) :=
    if p = 0 then componentBottom G i else state i p
  refine ⟨realize, fun i => by simp [realize], ?_, ?_⟩
  · intro i p q hpq
    by_cases hp : p = 0
    · rw [show realize i p = componentBottom G i by simp [realize, hp]]
      exact below_from_bottom _
    · have hq : q ≠ 0 := by
        intro hz
        apply hp
        apply Fin.ext
        change p.val = 0
        change p.val ≤ q.val at hpq
        rw [hz] at hpq
        exact Nat.eq_zero_of_le_zero hpq
      simpa only [realize, ite_eq_right hp, ite_eq_right hq] using (spec i).1 p q hpq
  · intro i j
    by_cases hj : j = 0
    · subst j
      simp only [realize, ite_true, componentBottom, run_bottom, zeroTranscript, Fin.val_zero]
      rfl
    · rw [show realize i j = state i j by simp [realize, hj]]
      have ho := ((spec i).2.2.2 (state i j)).2
      rw [(spec i).2.1 j] at ho
      simpa [zeroTranscript] using ho

variable [Fintype I] [DecidableEq I]

theorem component_rank_is_grid (vertex : ∀ i, Fin (n i)) (g : (I → Bool) → Bool)
    (budget : I → Nat) (hbudget : ∀ i, IsRank (G i) (fun x => x (vertex i)) (topSystem (n i)) (budget i)) :
    IsComponentRank G vertex g (gridValue g budget) := by
  constructor
  · obtain ⟨realize, hbottom, hle, hout⟩ := realize_coordinates vertex budget hbudget
    have hpath := (grid_attained g budget).push id (· ≤ ·) (parity g) (fun _ _ => advance_mono)
      (fun _ => rfl)
    obtain ⟨v, hzero, hmono, hflip, hend, _⟩ := hpath.alternating (fun _ => le_rfl)
      (fun _ _ _ => le_trans)
    have hcap (j) : v j ≤ budget := le_trans (hmono _ _ (Fin.le_last j)) hend
    let states (j) (i : I) := realize i ⟨v j i, Nat.lt_succ_of_le (hcap j i)⟩
    have hproject (j) : componentOutput vertex g (states j) = parity g (v j) := by
      unfold componentOutput parity
      congr 1
      funext i
      exact hout i _
    refine ⟨states, ?_, fun p q hpq i => hle i _ _ (hmono p q hpq i), ?_⟩
    · funext i
      have hi : (⟨v 0 i, Nat.lt_succ_of_le (hcap 0 i)⟩ : Fin (budget i + 1)) = 0 :=
        Fin.ext (congrFun hzero i)
      change realize i ⟨v 0 i, _⟩ = componentBottom G i
      rw [hi, hbottom]
    · intro i
      rw [hproject, hproject]
      exact hflip i
  · intro k hk
    obtain ⟨s, _, hchain, hflip⟩ := hk
    let c (i : Fin (k + 1)) := coordinates vertex (s i)
    have hbound (i : Fin (k + 1)) : i.val ≤ gridValue g (c i) := by
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have hprior := grid_jump g (c i.castSucc) (c i.succ)
          (coordinates_mono vertex (hchain _ _ (Nat.le_succ _)))
        have hd : parity g (c i.castSucc) ≠ parity g (c i.succ) := by
          rw [← coordinates_output vertex g, ← coordinates_output vertex g]
          exact hflip i
        rw [bitChange, ite_eq_right hd] at hprior
        exact (Nat.succ_le_succ ih).trans hprior
    have hend := grid_jump g (c (Fin.last k)) budget (coordinate_bound vertex budget hbudget _)
    exact (hbound (Fin.last k)).trans (Nat.le_trans (Nat.le_add_right _ _) hend)

theorem independent_components_alt_eq_grid_dp (vertex : ∀ i, Fin (n i)) (g : (I → Bool) → Bool)
    (budget : I → Nat) (hbudget : ∀ i, IsRank (G i) (fun x => x (vertex i)) (topSystem (n i)) (budget i))
    (k : Nat) :
    IsComponentRank G vertex g k ↔ IsGridValue g budget k := by
  have hcomp := component_rank_is_grid vertex g budget hbudget
  have hg := is_grid_value g budget
  constructor
  · intro h
    have he : k = gridValue g budget := Nat.le_antisymm (hcomp.2 _ h.1) (h.2 _ hcomp.1)
    exact he.symm ▸ hg
  · intro h
    have he : k = gridValue g budget := Nat.le_antisymm (hg.2 _ h.1) (h.2 _ hg.1)
    exact he.symm ▸ hcomp

end ComponentGrid

end NPOracle
