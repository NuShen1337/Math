import Paper.Score

namespace NPOracle

variable {n : Nat} {G : SignedDAG n}

theorem mem_derivedPaths (i : Fin n) (xs : List (Fin n)) :
    xs ∈ derivedPaths G i ↔ DerivedWalk G i xs := by
  classical
  induction xs generalizing i with
  | nil =>
    rw [derivedPaths.eq_1 G i]
    exact ⟨fun _ => .stop i, fun _ => List.mem_cons_self⟩
  | cons j js ih =>
    rw [derivedPaths.eq_1 G i]
    constructor
    · intro hm
      have ht := (List.mem_cons.mp hm).resolve_left (by simp)
      obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp ht
      by_cases h : Derived G i k
      · rw [dite_eq_left h] at hk
        obtain ⟨ys, hys, he⟩ := List.mem_map.mp hk
        simp only [List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .step h ((ih k).mp hys)
      · simp [h] at hk
    · intro hw
      cases hw with
      | step h hp =>
        apply List.mem_cons_of_mem
        apply List.mem_flatMap.mpr
        refine ⟨j, List.mem_finRange j, ?_⟩
        rw [dite_eq_left h]
        exact List.mem_map.mpr ⟨js, (ih j).mpr hp, rfl⟩

private theorem length_flatMap_eq_sum {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun x => (f x).length).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem path_lengths_weight (G : SignedDAG n) :
    WeightEquation G (fun i => (derivedPaths G i).length) := by
  intro i
  change (derivedPaths G i).length = 1 + total (fun j => indicator (Derived G i j)
    (derivedPaths G j).length)
  rw [derivedPaths.eq_1 G i]
  change _ + 1 = _
  rw [length_flatMap_eq_sum, Nat.add_comm]
  apply congrArg (1 + ·)
  unfold total
  apply congrArg List.sum
  apply congrArg (fun f => (List.finRange n).map f)
  funext j
  by_cases h : Derived G i j <;> simp [h, indicator]

theorem derivedPaths_nodup (i : Fin n) : (derivedPaths G i).Nodup := by
  classical
  rw [derivedPaths.eq_1 G i, List.nodup_cons]
  constructor
  · intro hm
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hm
    by_cases h : Derived G i j <;> simp [h] at hj
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    constructor
    · intro j _
      by_cases h : Derived G i j
      · rw [dite_eq_left h, List.pairwise_map]
        exact (derivedPaths_nodup j).imp fun hne he => hne (List.cons.inj he).2
      · simp [h]
    · apply (List.nodup_finRange n).imp
      intro j k hjk x hx y hy he
      subst y
      by_cases hj : Derived G i j
      · by_cases hk : Derived G i k
        · rw [dite_eq_left hj] at hx
          rw [dite_eq_left hk] at hy
          obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨ys, _, he⟩ := List.mem_map.mp hy
          exact hjk (List.cons.inj he).1.symm
        · simp [hk] at hy
      · simp [hj] at hx
termination_by n - i.val
decreasing_by have := derived_lt h; omega

theorem weights_eq_path_count (G : SignedDAG n) (w : Fin n → Nat)
    (hw : WeightEquation G w) (i : Fin n) : w i = (derivedPaths G i).length :=
  congrFun (weight_unique hw (path_lengths_weight G)) i

end NPOracle
