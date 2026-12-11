import Paper.Score

namespace NPOracle

theorem parity_label_flips {a : Nat} (i : Fin a) :
    parityLabel i.castSucc ≠ parityLabel i.succ := by
  unfold parityLabel
  change (i.val % 2 == 1) ≠ ((i.val + 1) % 2 == 1)
  by_cases h : i.val % 2 = 0
  · have h' : (i.val + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h₀ : i.val % 2 = 1 := by omega
    have h' : (i.val + 1) % 2 = 0 := by omega
    simp [h₀, h']

/-- The adjacent-pair upper bound, scaled by the size of a finite random sample.
Its hypotheses allow repeated words and thus arbitrary rational mixtures. -/
theorem randomized_edge_bound {a draws : Nat} (words : Fin draws → Fin (a + 1) → Bool)
    (K correct : Nat) (hK : ∀ d, wordChanges (words d) ≤ K)
    (hc : ∀ i, correct ≤ positionCorrect words i) :
    a * (2 * correct) ≤ (a + K) * draws := by
  let flip (d : Fin draws) (i : Fin a) :=
    indicator (words d i.castSucc ≠ words d i.succ) 1
  have he (i : Fin a) : 2 * correct ≤ draws + total (fun d => flip d i) := by
    have hpoint (d : Fin draws) :
        indicator (words d i.castSucc = parityLabel i.castSucc) 1 +
          indicator (words d i.succ = parityLabel i.succ) 1 ≤ 1 + flip d i := by
      by_cases h₁ : words d i.castSucc = parityLabel i.castSucc
      · by_cases h₂ : words d i.succ = parityLabel i.succ
        · have hp : words d i.castSucc ≠ words d i.succ := by
            rw [h₁, h₂]
            exact parity_label_flips i
          change _ ≤ 1 + indicator (words d i.castSucc ≠ words d i.succ) 1
          rw [indicator_true h₁, indicator_true h₂, indicator_true hp]
          decide
        · rw [indicator_false h₂, indicator_true h₁]
          omega
      · rw [indicator_false h₁]
        by_cases h₂ : words d i.succ = parityLabel i.succ
        · simp [indicator_true h₂]
        · simp [indicator_false h₂]
    have h := total_le hpoint
    rw [total_add, total_add, total_const, Nat.mul_one] at h
    change positionCorrect words i.castSucc + positionCorrect words i.succ ≤ _ at h
    have hi := hc i.castSucc
    have hj := hc i.succ
    omega
  have hsum := total_le he
  rw [total_const, total_add, total_const, total_swap] at hsum
  have ht : total (fun d => total (flip d)) ≤ draws * K := by
    rw [← total_const K]
    exact total_le hK
  change _ ≤ a * draws + total (fun d => total (flip d)) at hsum
  rw [Nat.add_mul, Nat.mul_comm K draws]
  omega

private theorem total_succ_last {n : Nat} (f : Fin (n + 1) → Nat) :
    total f = total (fun i : Fin n => f i.castSucc) + f (Fin.last n) := by
  simp [total, List.finRange_succ_last, Function.comp_def]

private theorem errors_cover_edges {a : Nat} (w : Fin (a + 1) → Bool) :
    a ≤ wordChanges w + 2 * total (fun i => indicator (w i ≠ parityLabel i) 1) := by
  let err (i : Fin (a + 1)) := indicator (w i ≠ parityLabel i) 1
  have hpoint (i : Fin a) : 1 ≤ indicator (w i.castSucc ≠ w i.succ) 1 +
      (err i.castSucc + err i.succ) := by
    by_cases h₀ : w i.castSucc ≠ w i.succ
    · rw [indicator_true h₀]
      omega
    · by_cases h₁ : err i.castSucc = 0
      · have he : w i.castSucc = parityLabel i.castSucc := by
          apply Classical.byContradiction
          intro hn
          have hh : err i.castSucc = 1 := indicator_true hn
          omega
        have hbad : w i.succ ≠ parityLabel i.succ := by
          intro hs
          exact parity_label_flips i (he.symm.trans ((Classical.byContradiction h₀).trans hs))
        have ht : err i.succ = 1 := indicator_true hbad
        omega
      · omega
  have h := total_le hpoint
  rw [total_const, Nat.mul_one, total_add, total_add] at h
  have h₁ := total_succ err
  have h₂ := total_succ_last err
  change a ≤ wordChanges w + (total (fun i : Fin a => err i.castSucc) +
    total (fun i : Fin a => err i.succ)) at h
  change a ≤ wordChanges w + 2 * total err
  omega

theorem word_correct_upper {a K : Nat} (w : Fin (a + 1) → Bool) (hK : wordChanges w ≤ K) :
    total (fun i => indicator (w i = parityLabel i) 1) ≤ a + 1 - (a - K + 1) / 2 := by
  let good (i : Fin (a + 1)) := indicator (w i = parityLabel i) 1
  let bad (i : Fin (a + 1)) := indicator (w i ≠ parityLabel i) 1
  have he : ∀ i, good i + bad i = 1 := by
    intro i
    by_cases h : w i = parityLabel i <;> simp [good, bad, indicator, h]
  have ht := congrArg total (funext he)
  rw [total_add, total_const, Nat.mul_one] at ht
  have ha := errors_cover_edges w
  change a ≤ wordChanges w + 2 * total bad at ha
  change total good ≤ _
  omega

/-- The uniform-position upper bound counts the minimum number of errors in each word. -/
theorem randomized_position_bound {a draws : Nat} (words : Fin draws → Fin (a + 1) → Bool)
    (K correct : Nat) (hK : ∀ d, wordChanges (words d) ≤ K)
    (hc : ∀ i, correct ≤ positionCorrect words i) :
    (a + 1) * correct ≤ draws * (a + 1 - (a - K + 1) / 2) := by
  let good (d : Fin draws) (i : Fin (a + 1)) := indicator (words d i = parityLabel i) 1
  have hp (d : Fin draws) : total (good d) ≤ a + 1 - (a - K + 1) / 2 :=
    word_correct_upper (words d) (hK d)
  have hl := total_le hc
  rw [total_const] at hl
  change (a + 1) * correct ≤ total (fun i => total (fun d => good d i)) at hl
  rw [total_swap] at hl
  apply Nat.le_trans hl
  rw [← total_const (a + 1 - (a - K + 1) / 2)]
  exact total_le hp

private def rotate {n : Nat} (amount : Nat) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(i.val + amount) % (n + 1), Nat.mod_lt _ (by omega)⟩

private theorem rotate_zero {n : Nat} (i : Fin (n + 1)) : rotate 0 i = i :=
  Fin.ext (by simp [rotate, Nat.mod_eq_of_lt i.isLt])

private theorem rotate_add {n : Nat} (u v : Nat) (i : Fin (n + 1)) :
    rotate (u + v) i = rotate v (rotate u i) := by
  apply Fin.ext
  simp [rotate, Nat.add_assoc, Nat.mod_add_mod]

private theorem rotate_castSucc {n : Nat} (i : Fin n) : rotate 1 i.castSucc = i.succ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)

private theorem rotate_last (n : Nat) : rotate 1 (Fin.last n) = 0 := by
  apply Fin.ext
  simp [rotate]

private theorem total_rotate {n : Nat} (f : Fin (n + 1) → Nat) (u : Nat) :
    total (fun i => f (rotate u i)) = total f := by
  induction u generalizing f with
  | zero => simp [rotate_zero]
  | succ u ih =>
    have he : (fun i => f (rotate (u + 1) i)) =
        fun i => f (rotate 1 (rotate u i)) := funext fun i => congrArg f (rotate_add u 1 i)
    rw [he, ih (fun i => f (rotate 1 i))]
    rw [total_succ_last (fun i => f (rotate 1 i)), total_succ f]
    simp [rotate_castSucc, rotate_last, Nat.add_comm]

private def selected {n : Nat} (s : Nat) (i : Fin n) : Bool :=
  decide (i.val < 2 * s ∧ i.val % 2 = 0)

private theorem selected_count {n : Nat} (s : Nat) (h : 2 * s ≤ n) :
    total (fun i : Fin n => if selected s i then 1 else 0) = s := by
  induction s generalizing n with
  | zero => simp [selected, total_zero]
  | succ s ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n =>
        rw [total_succ, total_succ (fun i : Fin (n + 1) => if selected (s + 1) i.succ then 1 else 0)]
        have ha : selected (s + 1) (0 : Fin (n + 2)) = true := by
          simp only [selected, Fin.val_zero, Nat.zero_mod, and_true, decide_eq_true_eq]
          omega
        have hb : selected (s + 1) (1 : Fin (n + 2)) = false := by
          change selected (s + 1) (0 : Fin (n + 1)).succ = false
          simp [selected]
        have ht (i : Fin n) : selected (s + 1) i.succ.succ = selected s i := by
          apply Bool.eq_iff_iff.mpr
          simp only [selected, Fin.val_succ, decide_eq_true_eq]
          omega
        simp [ha, hb, ht, ih (by omega : 2 * s ≤ n), Nat.add_comm]

private theorem selected_no_neighbors {n : Nat} {s : Nat} (h : 2 * s ≤ n + 1)
    (i : Fin (n + 1)) : selected s i = true → selected s (rotate 1 i) = false := by
  intro hi
  have hsel : i.val < 2 * s ∧ i.val % 2 = 0 := of_decide_eq_true hi
  have hb : i.val + 1 < n + 1 := by omega
  have hrot : (rotate 1 i).val = i.val + 1 := Nat.mod_eq_of_lt hb
  simp only [selected, hrot, decide_eq_false_iff_not]
  omega

private theorem rotated_no_neighbors {n s : Nat} (h : 2 * s ≤ n + 1) (u : Nat)
    (i : Fin (n + 1)) : selected s (rotate u i) = true →
      selected s (rotate u (rotate 1 i)) = false := by
  rw [← rotate_add 1 u, Nat.add_comm 1 u, rotate_add u 1]
  exact selected_no_neighbors h _

private theorem total_mask_rotation {n s : Nat} (h : 2 * s ≤ n + 1) (u : Nat) :
    total (fun i : Fin (n + 1) => if selected s (rotate u i) then 1 else 0) = s := by
  rw [total_rotate (fun i => if selected s i then 1 else 0)]
  exact selected_count s h

private theorem total_mask_at_fixed_position {n s : Nat} (h : 2 * s ≤ n + 1)
    (i : Fin (n + 1)) :
    total (fun d : Fin (n + 1) => if selected s (rotate d.val i) then 1 else 0) = s := by
  have he (d : Fin (n + 1)) : rotate d.val i = rotate i.val d :=
    Fin.ext (by simp [rotate, Nat.add_comm])
  simpa only [he] using total_mask_rotation h i.val

private def corrupt {a : Nat} (e : Fin (a + 1) → Bool) (i : Fin (a + 1)) : Bool :=
  Bool.xor (parityLabel i) (e i)

private def bitWeight (b : Bool) : Nat := if b then 1 else 0

private theorem corrupt_edge_identity {a : Nat} (e : Fin (a + 1) → Bool)
    (h : ∀ i : Fin a, e i.castSucc = true → e i.succ = false) :
    wordChanges (corrupt e) +
      total (fun i : Fin a => bitWeight (e i.castSucc)) +
      total (fun i : Fin a => bitWeight (e i.succ)) = a := by
  have he (i : Fin a) :
      indicator (corrupt e i.castSucc ≠ corrupt e i.succ) 1 +
        bitWeight (e i.castSucc) + bitWeight (e i.succ) = 1 := by
    have hp := parity_label_flips i
    have hne := h i
    generalize ha : parityLabel i.castSucc = p at hp ⊢
    generalize hb : parityLabel i.succ = q at hp ⊢
    generalize ha' : e i.castSucc = p' at hne ⊢
    generalize hb' : e i.succ = q' at hne ⊢
    unfold corrupt
    rw [ha, hb, ha', hb']
    cases p <;> cases q <;> cases p' <;> cases q' <;>
      simp [bitWeight, indicator] <;> simp at hp hne
  have ht := congrArg total (funext he)
  rw [total_add, total_add, total_const, Nat.mul_one] at ht
  exact ht

private theorem correct_complement {a draws : Nat} (mask : Fin draws → Fin (a + 1) → Bool)
    (i : Fin (a + 1)) :
    positionCorrect (fun d => corrupt (mask d)) i + total (fun d => bitWeight (mask d i)) = draws := by
  have h (d : Fin draws) :
      indicator (corrupt (mask d) i = parityLabel i) 1 + bitWeight (mask d i) = 1 := by
    cases hp : parityLabel i <;> cases hm : mask d i <;> simp [corrupt, bitWeight, indicator, hp, hm]
  have ht := congrArg total (funext h)
  rw [total_add, total_const, Nat.mul_one] at ht
  exact ht

/-- The even-deficit rotation uses A draws and repeats the first mask bit at the last position. -/
theorem even_rotation_attains (n s : Nat) (h : 2 * s ≤ n + 1) :
    ∃ words : Fin (n + 1) → Fin (n + 2) → Bool,
      (∀ d, wordChanges (words d) = n + 1 - 2 * s) ∧
      ∀ i, positionCorrect words i = n + 1 - s := by
  let foldEnd : Fin (n + 2) → Fin (n + 1) := Fin.lastCases 0 id
  let mask (d : Fin (n + 1)) (i : Fin (n + 2)) := selected s (rotate d.val (foldEnd i))
  have hp (i : Fin (n + 1)) : foldEnd i.castSucc = i := Fin.lastCases_castSucc i
  have hn (i : Fin (n + 1)) : foldEnd i.succ = rotate 1 i := by
    induction i using Fin.lastCases with
    | last =>
      change foldEnd (Fin.last (n + 1)) = _
      simp only [foldEnd, Fin.lastCases_last, rotate_last]
    | cast i =>
      change foldEnd i.succ.castSucc = rotate 1 i.castSucc
      rw [hp, rotate_castSucc]
  refine ⟨fun d => corrupt (mask d), ?_, ?_⟩
  · intro d
    have hne (i : Fin (n + 1)) :
        mask d i.castSucc = true → mask d i.succ = false := by
      simpa only [mask, hp, hn] using rotated_no_neighbors h d.val i
    have he := corrupt_edge_identity (mask d) hne
    have h₁ : total (fun i : Fin (n + 1) => bitWeight (mask d i.castSucc)) = s := by
      simpa only [bitWeight, mask, hp] using total_mask_rotation h d.val
    have h₂ : total (fun i : Fin (n + 1) => bitWeight (mask d i.succ)) = s := by
      have ht := total_rotate (fun i : Fin (n + 1) => bitWeight (selected s (rotate d.val i))) 1
      simp only [mask, hn]
      rw [ht]
      exact total_mask_rotation h d.val
    rw [h₁, h₂] at he
    change wordChanges (corrupt (mask d)) = _
    omega
  · intro i
    have ht := correct_complement mask i
    have hsum : total (fun d => bitWeight (mask d i)) = s :=
      total_mask_at_fixed_position h (foldEnd i)
    omega

/-- The odd-deficit rotation uses A+1 draws; deleting the closing edge loses at most one error. -/
theorem odd_rotation_attains (a s : Nat) (h : 2 * s ≤ a + 1) :
    ∃ words : Fin (a + 1) → Fin (a + 1) → Bool,
      (∀ d, wordChanges (words d) ≤ a - (2 * s - 1)) ∧
      ∀ i, positionCorrect words i = a + 1 - s := by
  let mask (d i : Fin (a + 1)) := selected s (rotate d.val i)
  refine ⟨fun d => corrupt (mask d), ?_, ?_⟩
  · intro d
    have hne (i : Fin a) : mask d i.castSucc = true → mask d i.succ = false := by
      simpa only [mask, rotate_castSucc] using rotated_no_neighbors h d.val i.castSucc
    have hlast : mask d (Fin.last a) = true → mask d 0 = false := by
      simpa only [mask, rotate_last] using rotated_no_neighbors h d.val (Fin.last a)
    have hend : bitWeight (mask d (Fin.last a)) + bitWeight (mask d 0) ≤ 1 := by
      cases h₁ : mask d (Fin.last a) <;> cases h₂ : mask d 0 <;> simp_all [bitWeight]
    have he := corrupt_edge_identity (mask d) hne
    have hsum : total (fun i => bitWeight (mask d i)) = s := total_mask_rotation h d.val
    have ht₁ := total_succ_last (fun i => bitWeight (mask d i))
    have ht₂ := total_succ (fun i => bitWeight (mask d i))
    change wordChanges (corrupt (mask d)) ≤ _
    omega
  · intro i
    have ht := correct_complement mask i
    have hsum : total (fun d => bitWeight (mask d i)) = s :=
      total_mask_at_fixed_position h i
    omega

theorem exact_randomized_words (a K : Nat) (ha : 0 < a) (hK : K ≤ a) :
    if (a - K) % 2 = 0 then ExactWordSuccess a K a (a - (a - K) / 2)
    else ExactWordSuccess a K (a + 1) (a + 1 - (a - K + 1) / 2) := by
  by_cases h : (a - K) % 2 = 0
  · rw [ite_eq_left h]
    let s := (a - K) / 2
    have h₀ : 2 * s = a - K := by dsimp [s]; omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨words, hw, hs⟩ := even_rotation_attains n s (by omega)
    refine ⟨⟨words, fun d => ?_, hs⟩, ?_⟩
    · have he := hw d
      omega
    · intro samples words correct hw hc
      have he := randomized_edge_bound words K correct hw hc
      have hb : n + 1 + K = 2 * (n + 1 - s) := by omega
      rw [hb] at he
      have ht : 2 * ((n + 1) * correct) ≤ 2 * ((n + 1 - s) * samples) := by
        simpa only [Nat.mul_left_comm, Nat.mul_assoc] using he
      have hp := Nat.le_of_mul_le_mul_left ht (by decide : 0 < 2)
      change (n + 1) * correct ≤ samples * (n + 1 - s)
      rwa [Nat.mul_comm samples (n + 1 - s)]
  · rw [ite_eq_right h]
    let s := (a - K + 1) / 2
    have h₀ : 2 * s - 1 = a - K := by dsimp [s]; omega
    have hr : 2 * s ≤ a + 1 := by dsimp [s]; omega
    obtain ⟨words, hw, hs⟩ := odd_rotation_attains a s hr
    exact ⟨⟨words, fun d => by have he := hw d; omega, hs⟩,
      fun _ words correct hw hc => randomized_position_bound words K correct hw hc⟩

theorem exact_randomized_zero (K : Nat) : ExactWordSuccess 0 K 1 1 := by
  refine ⟨⟨fun _ _ => false, fun _ => by simp [wordChanges, total], ?_⟩, ?_⟩
  · intro i
    have he : i = 0 := Fin.ext (by omega)
    subst i
    simp [positionCorrect, parityLabel, indicator, total_const]
  · intro samples words correct _ hc
    have hb : positionCorrect words 0 ≤ samples := by
      unfold positionCorrect
      calc
        _ ≤ total (fun _ : Fin samples => 1) := by
          apply total_le
          intro i
          by_cases h : words i 0 = parityLabel (0 : Fin 1) <;> simp [indicator, h]
        _ = samples := by rw [total_const, Nat.mul_one]
    have hl := hc 0
    omega

end NPOracle
