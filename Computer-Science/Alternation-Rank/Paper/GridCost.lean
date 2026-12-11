import Paper.GridCostModel
import Paper.ComponentGrid

namespace NPOracle.ComponentGrid.Memo

variable {I : Type} [DecidableEq I] [Fintype I] {a : Point I}

omit [Fintype I] in
private theorem prev_point (x : Cell a) (i : I) : point (prev x i) = lower (point x) i := by
  funext j
  by_cases h : j = i <;> try subst j
  all_goals simp_all [point,prev,lower]

private theorem smaller (x : Cell a) (i : I) (hi : i ∈ inputs x) :
    level (prev x i) < level x := by
  simp [inputs] at hi
  apply Finset.sum_lt_sum
  · intro j _
    by_cases h : j = i <;> try subst j
    all_goals simp_all [prev]
  · exact ⟨i,Finset.mem_univ _,by simp [prev]; omega⟩

variable (g : (I → Bool) → Bool)

private theorem step (x : Cell a) (s : State a)
    (ok : ∀ i ∈ inputs x, s.table (prev x i) = gridValue g (point (prev x i))) :
    (visit g x s).table x = gridValue g (point x) := by
  simp only [visit,Function.update_self]
  conv_rhs => rw [gridValue]
  simp only [dite_eq_ite]
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    refine le_trans ?_ (Finset.le_sup (f := _) (Finset.mem_univ i))
    have pos : 0 < point x i := (Finset.mem_filter.mp hi).2
    rw [ok i hi,prev_point,ite_eq_left pos]
  · apply Finset.sup_le
    intro i _
    split
    next hi =>
      have mem : i ∈ inputs x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      apply le_trans _ (Finset.le_sup (f := _) mem)
      rw [ok i mem,prev_point]
    next => exact Nat.zero_le _

private theorem correct (xs : List (Cell a))
    (sorted : xs.Pairwise (fun x y => level y ≤ level x))
    (closed : ∀ x ∈ xs, ∀ i ∈ inputs x, prev x i ∈ xs) :
    ∀ x ∈ xs, (fill g xs).table x = gridValue g (point x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨le,sorted⟩ := List.pairwise_cons.mp sorted
    have tail (y) (hy : y ∈ x :: xs) (i) (hi : i ∈ inputs y) : prev y i ∈ xs := by
      have hyx : level y ≤ level x := by
        rcases List.mem_cons.mp hy with rfl | h
        · exact le_rfl
        · exact le y h
      exact (List.mem_cons.mp (closed y hy i hi)).resolve_left
        (fun eq => ((smaller y i hi).trans_le hyx).ne (congrArg level eq))
    have ih' := ih sorted (fun y h => tail y (List.mem_cons_of_mem _ h))
    intro y hy
    change (visit g x (fill g xs)).table y = _
    by_cases eq : y = x
    · subst y
      exact step g x _ fun i hi => ih' _ (tail x (by simp) i hi)
    · simp only [visit, Function.update_of_ne eq]
      exact ih' y ((List.mem_cons.mp hy).resolve_left eq)

theorem table (x : Cell a) : (solve g a).table x = gridValue g (point x) := by
  have all (y : Cell a) : y ∈ schedule a := by simp [schedule,order]
  apply correct g (schedule a) _ (fun _ _ _ _ => all _) x (all x)
  unfold schedule order
  have h := List.pairwise_mergeSort (le := fun x y : Cell a => decide (level y ≤ level x))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ h k => k.trans h)
    (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => le_total _ _)
    (Finset.univ : Finset (Cell a)).toList
  simpa only [decide_eq_true_eq] using h

theorem rank {n : I → Nat} {G : ∀ i, SignedDAG (n i)} (vertex : ∀ i, Fin (n i))
    (h : ∀ i, IsRank (G i) (fun x => x (vertex i)) (topSystem (n i)) (a i)) :
    IsComponentRank G vertex g ((solve g a).table (last a)) := by
  rw [table]
  exact component_rank_is_grid vertex g a h

private theorem counts (xs : List (Cell a)) :
    (fill g xs).writes = xs.length ∧
    (fill g xs).reads = (xs.map fun x => (inputs x).card).sum := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    change (fill g xs).writes + 1 = xs.length + 1 ∧
      (fill g xs).reads + (inputs x).card = (inputs x).card + _
    rw [ih.1,ih.2,Nat.add_comm _ (inputs x).card]
    exact ⟨rfl,rfl⟩

/-- The table has one natural-number slot per cell. Reads count incoming
edges, excluding enumeration, sorting and evaluation of the outer function. -/
theorem cost (a : Point I) :
    Fintype.card (Cell a) = ∏ i, (a i + 1) ∧
    (solve g a).writes = ∏ i, (a i + 1) ∧
    (solve g a).reads = ∑ x : Cell a, (inputs x).card ∧
    (solve g a).reads ≤ (∏ i, (a i + 1)) * Fintype.card I := by
  obtain ⟨w,r⟩ := counts g (schedule a)
  have perm : (schedule a).Perm (Finset.univ : Finset (Cell a)).toList :=
    List.mergeSort_perm _ _
  rw [perm.length_eq,Finset.length_toList,Finset.card_univ,grid_state_count] at w
  rw [(perm.map _).sum_eq,Finset.sum_map_toList] at r
  refine ⟨grid_state_count a,w,r,?_⟩
  unfold solve
  rw [r]
  calc
    _ ≤ ∑ _ : Cell a, Fintype.card I :=
      Finset.sum_le_sum fun x _ => Finset.card_le_univ (inputs x)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,grid_state_count]; rfl

end NPOracle.ComponentGrid.Memo
