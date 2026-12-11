import Paper.EmptyIndependentModel
import Paper.Alternation

namespace NPOracle.EmptyIndependent
variable {n k : Nat}

theorem copies_card (s : Finset (Fin n)) : (copies s).card = 2 * s.card := by
  simp [copies, Nat.mul_comm]

theorem mem_copies {s : Finset (Fin n)} {i : Fin (n * 2)} :
    i ∈ copies s ↔ origin i ∈ s := by
  constructor
  · intro hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
    simpa [origin] using (Finset.mem_product.mp ha).1
  · intro hi
    exact Finset.mem_map.mpr ⟨finProdFinEquiv.symm i,
      Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, finProdFinEquiv.apply_symm_apply i⟩

theorem project_independent (H : Graph n) (t : Finset (Fin (n * 2)))
    (ht : independent (doubled H) t) :
    independent H (t.image origin) = true ∧ t.card ≤ 2 * (t.image origin).card := by
  rw [independent, decide_eq_true_eq] at ht ⊢
  constructor
  · intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    exact ht i hi j hj
  · rw [← copies_card]
    exact Finset.card_le_card fun i hi => mem_copies.mpr (Finset.mem_image_of_mem _ hi)

private theorem lower (H : Graph n) (s : Finset (Fin n)) (hs : independent H s)
    (hk : k ≤ 2 * s.card) :
    RankAtLeast (empty (n * 2)) (output H) (topSystem _) k := by
  rw [← copies_card] at hk
  let t := copies s
  let e : Fin t.card ↪ Fin (n * 2) :=
    t.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let a (j : Fin (k + 1)) := Finset.univ.map ((Fin.castLEEmb
    (Nat.le_trans (Nat.le_of_lt_succ j.isLt) hk)).trans e)
  let v (j : Fin (k + 1)) : Transcript (n * 2) := fun i => decide (i ∈ a j)
  have sv (j) : support (v j) = a j := by ext; simp [support, v]
  have sub (j) : a j ⊆ t := by
    intro i hi
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hi
    exact (t.equivFin.symm ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.le_trans (Nat.le_of_lt_succ j.isLt) hk)⟩).property
  have out (j) : output H (v j) = (j.val % 2 == 1) := by
    have hi : independent (doubled H) (a j) = true := by
      simp only [independent, decide_eq_true_eq] at hs ⊢
      exact fun i hi l hl => hs _ (mem_copies.mp (sub j hi)) _ (mem_copies.mp (sub j hl))
    simp [output, sv, hi, show (a j).card = j.val by simp [a]]
  apply (rank_certificate _ _ _ (fun _ _ _ _ _ => trivial) _).mpr
  refine ⟨v, ?_, ?_, ?_, fun _ _ _ _ => trivial⟩
  · funext i
    simp [v, zeroTranscript, a]
  · intro j
    rw [out, out]
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases h : j.val % 2 = 1
    · simp [h, show (j.val + 1) % 2 ≠ 1 by omega]
    · simp [h, show (j.val + 1) % 2 = 1 by omega]
  · intro j l hj i hi _
    simp only [v, decide_eq_true_eq] at hi ⊢
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_map.mpr ⟨⟨u.val, Nat.lt_trans u.isLt hj⟩, Finset.mem_univ _, rfl⟩

theorem threshold (H : Graph n) (k : Nat) :
    RankAtLeast (empty (n * 2)) (output H) (topSystem _) k ↔
      ∃ s, independent H s = true ∧ k ≤ 2 * s.card := by
  refine ⟨?_, fun ⟨s, hs, hk⟩ => lower H s hs hk⟩
  intro h
  by_cases h0 : k = 0
  · exact ⟨∅, by simp [independent], by omega⟩
  obtain ⟨v, hz, ha, hc, _⟩ := (rank_certificate _ _ _ (fun _ _ _ _ _ => trivial) _).mp h
  have grow (j : Fin (k + 1)) : j.val ≤ (support (v j)).card := by
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have sub : support (v j.castSucc) ⊆ support (v j.succ) := by
        intro i hi
        simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hc j.castSucc j.succ Fin.castSucc_lt_succ i hi
          (fun _ => ⟨fun h => h.elim, fun h => h.elim⟩)
      have ne : support (v j.castSucc) ≠ support (v j.succ) := by
        intro he
        apply ha j
        simp only [output, he]
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih
        (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩)))
  let j : Fin (k + 1) := ⟨if k % 2 = 1 then k else k - 1, by split <;> omega⟩
  have odd : j.val % 2 = 1 := by simp only [j]; split <;> omega
  have near : k ≤ j.val + 1 := by simp only [j]; split <;> omega
  have yes : output H (v j) = true := by
    rw [flip_parity ha j, hz, odd]
    simp [output, support, zeroTranscript]
  obtain ⟨hi, hp⟩ := Bool.and_eq_true _ _ |>.mp yes
  have ht := project_independent H (support (v j)) hi
  refine ⟨_, ht.1, ?_⟩
  have := grow j
  have := ht.2
  simp only [beq_iff_eq] at hp
  omega

theorem independent_iff (H : Graph n) (k : Nat) :
    (∃ s, independent H s = true ∧ k ≤ s.card) ↔
    RankAtLeast (empty (n * 2)) (output H) (topSystem _) (2 * k) := by
  rw [threshold]
  exact exists_congr fun _ => and_congr_right fun _ => by omega

theorem exact_rank (H : Graph n) (s : Finset (Fin n)) (hs : independent H s)
    (best : ∀ t, independent H t = true → t.card ≤ s.card) :
    IsRank (empty (n * 2)) (output H) (topSystem _) (2 * s.card) := by
  refine ⟨lower H s hs le_rfl, ?_⟩
  intro l hl
  obtain ⟨t, ht, hb⟩ := (threshold H l).mp hl
  exact hb.trans (Nat.mul_le_mul_left 2 (best t ht))

end NPOracle.EmptyIndependent
