import Paper.Transcript

namespace NPOracle

variable {n : Nat} {G : SignedDAG n} {F H : System n}

theorem activate_respects (hx : Respects G F) (x : Transcript n) (i : Fin n) :
    Respects G (Activate G F x i) := by
  intro j p q hpq h
  rcases h with h | ⟨he, h⟩
  · exact Or.inl (hx j p q hpq h)
  · exact Or.inr ⟨he, localLE_trans h hpq⟩

theorem first_disagreement {x y : Transcript n} (hxy : x ≠ y) :
    ∃ i, x i ≠ y i ∧ history x i = history y i := by
  classical
  let xs := (List.finRange n).filter fun i => decide (x i ≠ y i)
  cases hm : xs.min? with
  | none =>
    have hz := List.min?_eq_none_iff.mp hm
    apply False.elim
    apply hxy
    funext i
    apply Classical.byContradiction
    intro h
    have hmem : i ∈ xs := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [h]⟩
    simp [hz] at hmem
  | some i =>
    have ⟨hi, hl⟩ := List.min?_eq_some_iff.mp hm
    refine ⟨i, of_decide_eq_true (List.mem_filter.mp hi).2, prefix_congr fun j hj => ?_⟩
    apply Classical.byContradiction
    intro h
    have hmem : j ∈ xs := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [h]⟩
    have := hl j hmem
    omega

theorem earlier_agree {x y : Transcript n} {i : Fin n}
    (hp : history x i = history y i) (j : Fin n) (hj : j.val < i.val) : x j = y j :=
  congrFun hp ⟨j.val, hj⟩

theorem binary_bound {n : Nat} (x : Transcript n) : binaryValue x < 2 ^ n := by
  induction n with
  | zero => simp [binaryValue]
  | succ n ih =>
    have h := ih (fun j : Fin n => x j.succ)
    rw [binaryValue, Nat.pow_succ]
    cases x 0 <;> simp <;> omega

theorem binary_rises {n : Nat} {x y : Transcript n} {i : Fin n}
    (hx : x i = false) (hy : y i = true) (hp : history x i = history y i) :
    binaryValue x < binaryValue y := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      have h := binary_bound (fun j : Fin n => x j.succ)
      rw [binaryValue, binaryValue, hx, hy]
      simp
      omega
    | succ i =>
      have h₀ : x 0 = y 0 := earlier_agree hp 0 (by simp)
      have ht : history (fun j : Fin n => x j.succ) i =
          history (fun j : Fin n => y j.succ) i := by
        apply prefix_congr
        intro j hj
        exact earlier_agree hp j.succ (by simpa using hj)
      have hh := ih hx hy ht
      rw [binaryValue, binaryValue, h₀]
      exact Nat.add_lt_add_left hh _

/-- Every certifiable transcript distinct from the canonical one is smaller in binary order. -/
theorem certified_binary_lt {a b : Transcript n}
    (ha : Runs F a) (hb : Certified F b) (hne : b ≠ a) : binaryValue b < binaryValue a := by
  obtain ⟨i, hi, hp⟩ := first_disagreement hne
  have hb₀ : b i = false := by
    cases he : b i
    · rfl
    · have ht := (ha i).mpr (hp ▸ hb i i.isLt he)
      exact False.elim (hi (he.trans ht.symm))
  have ha₁ : a i = true := by
    cases he : a i
    · exact False.elim (hi (hb₀.trans he.symm))
    · rfl
  exact binary_rises hb₀ ha₁ hp

theorem canonical_binary_monotone (hle : Below F H) :
    binaryValue (run F) ≤ binaryValue (run H) := by
  by_cases he : run F = run H
  · simp [he]
  · apply Nat.le_of_lt
    refine certified_binary_lt (run_spec H) ?_ he
    intro i _ hi
    exact hle i _ ((run_spec F i).mp hi)

theorem activation_progress (x : Transcript n) (i : Fin n) (hx : Runs F x)
    (hxi : x i = false) (y : Transcript n) (hy : Runs (Activate G F x i) y) :
    binaryValue x < binaryValue y := by
  have he : ∀ k (j : Fin n), j.val = k → k < i.val → x j = y j := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro j hj hji
      have hjne : j ≠ i := by omega
      have hp : history x j = history y j :=
        prefix_congr fun l hl => ih _ (by omega) l rfl (by omega)
      apply Bool.eq_iff_iff.mpr
      rw [hx j, hy j, hp]
      simp [Activate, hjne]
  have hp : history x i = history y i := prefix_congr fun j hj => he _ j rfl hj
  have hit : y i = true := (hy i).mpr (Or.inr ⟨rfl, hp ▸ localLE_refl _ _⟩)
  exact binary_rises hxi hit hp

theorem activation_normal_form (G : SignedDAG n) (F H : System n)
    (hF : Respects G F) (hH : Respects G H) (hle : Below F H) :
    ∃ C, Respects G C ∧ Below C H ∧ ActivationChain G F C ∧ run C = run H := by
  by_cases he : run F = run H
  · exact ⟨F, hF, hle, .refl F, he⟩
  obtain ⟨i, hne, hp⟩ := first_disagreement he
  have hf : run F i = false := by
    cases ht : run F i
    · rfl
    · apply False.elim
      apply hne
      exact ht.trans (((run_spec H) i).mpr (hp ▸ hle i _ (((run_spec F) i).mp ht))).symm
  have hh : run H i = true := by
    cases ht : run H i
    · exact False.elim (hne (hf.trans ht.symm))
    · rfl
  let J := Activate G F (run F) i
  have hj : Below J H := by
    intro j p ht
    rcases ht with ht | ⟨rfl, ht⟩
    · exact hle j p ht
    · exact hH j _ _ ht (hp.symm ▸ ((run_spec H) j).mp hh)
  have hprogress := activation_progress (G := G) (run F) i (run_spec F) hf (run J) (run_spec J)
  have hbound := binary_bound (run J)
  obtain ⟨C, hc, hch, hsteps, hr⟩ :=
    activation_normal_form G J H (activate_respects hF _ _) hH hj
  exact ⟨C, hc, hch, .cons ⟨run F, i, run_spec F, hf, rfl⟩ hsteps, hr⟩
termination_by 2 ^ n - binaryValue (run F)
decreasing_by
  change 2 ^ n - binaryValue (run J) < 2 ^ n - binaryValue (run F)
  omega

end NPOracle
