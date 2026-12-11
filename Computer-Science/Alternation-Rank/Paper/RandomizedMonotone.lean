import Paper.MonotoneBatches
import Paper.RandomizedQuery
import Paper.CompleteNegative

namespace NPOracle

private theorem total_adjacent_differences {a : Nat} (f : Fin (a + 1) → Nat)
    (hm : ∀ i : Fin a, f i.castSucc ≤ f i.succ) :
    total (fun i : Fin a => f i.succ - f i.castSucc) + f 0 = f (Fin.last a) := by
  induction a with
  | zero =>
    have he : Fin.last 0 = (0 : Fin 1) := Fin.ext rfl
    simp [he, total]
  | succ a ih =>
    have htail := ih (fun i : Fin (a + 1) => f i.succ) (fun i => hm i.succ)
    rw [total_succ]
    have hb := hm 0
    change (f (0 : Fin (a + 1)).succ - f 0) +
      total (fun i : Fin a => f i.succ.succ - f i.castSucc.succ) + f 0 = f (Fin.last (a + 1))
    change total (fun i : Fin a => f i.succ.succ - f i.castSucc.succ) +
      f (0 : Fin (a + 1)).succ = f (Fin.last (a + 1)) at htail
    change f 0 ≤ f (0 : Fin (a + 1)).succ at hb
    omega

theorem batch_prediction_changes {X : Type} {le : X → X → Prop} {a r m : Nat}
    (p : MonotoneBatchPlan X le r m) (states : Fin (a + 1) → X)
    (hm : ∀ i j, i ≤ j → le (states i) (states j)) (offset : Bool) :
    wordChanges (fun i => Bool.xor offset (p.eval (states i))) ≤
      min a (balancedCapacity r m - 1) := by
  let f (i : Fin (a + 1)) := p.code (states i)
  let w (i : Fin (a + 1)) := Bool.xor offset (p.eval (states i))
  have hstep (i : Fin a) := p.code_ordered
    (states i.castSucc) (states i.succ) (hm _ _ (Nat.le_succ _))
  have hle₁ : wordChanges w ≤ a := by
    have ht : wordChanges w ≤ total (fun _ : Fin a => 1) := by
      apply total_le
      intro i
      by_cases he : w i.castSucc = w i.succ <;> simp [indicator, he]
    simpa [total_const] using ht
  have hle₂ : wordChanges w ≤ total (fun i : Fin a => f i.succ - f i.castSucc) := by
    apply total_le
    intro i
    by_cases h : w i.castSucc = w i.succ
    · simp [indicator, h]
    · have he : p.eval (states i.castSucc) ≠ p.eval (states i.succ) :=
        fun hs => h (congrArg (Bool.xor offset) hs)
      have hcode : f i.castSucc < f i.succ := Nat.lt_of_le_of_ne (hstep i).1
        (fun eq => he ((hstep i).2 eq))
      change indicator (w i.castSucc ≠ w i.succ) 1 ≤ _
      rw [indicator_true h]
      omega
  have htel := total_adjacent_differences f (fun i => (hstep i).1)
  have hc := p.code_bounded (states (Fin.last a))
  change f (Fin.last a) < _ at hc
  change wordChanges w ≤ min a (balancedCapacity r m - 1)
  exact Nat.le_min.mpr ⟨hle₁, by omega⟩

def extendWord {a : Nat} (w : Fin (a + 1) → Bool) (i : Nat) : Bool :=
  if hi : i < a + 1 then w ⟨i, hi⟩ else false

private theorem map_val_finRange (a : Nat) :
    (List.finRange a).map Fin.val = List.range a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [List.finRange_succ, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Fin.val_zero]
    congr 1
    change (List.finRange a).map (Nat.succ ∘ Fin.val) =
      (List.range a).map Nat.succ
    rw [← List.map_map, ih]

theorem prefixChanges_wordChanges {a : Nat} (w : Fin (a + 1) → Bool) :
    prefixChanges (extendWord w) a = wordChanges w := by
  unfold prefixChanges wordChanges total
  rw [← map_val_finRange a, List.map_map]
  apply congrArg List.sum
  apply congrArg (fun f => (List.finRange a).map f)
  funext i
  have hl : i.val < a + 1 := Nat.lt_trans i.isLt (Nat.lt_succ_self _)
  have hr : i.val + 1 < a + 1 := Nat.succ_lt_succ i.isLt
  have he : extendWord w i.val = w i.castSucc := by
    rw [extendWord, dite_eq_left hl]
    exact congrArg w (Fin.ext rfl)
  have he' : extendWord w (i.val + 1) = w i.succ := by
    rw [extendWord, dite_eq_left hr]
    exact congrArg w (Fin.ext rfl)
  simp only [Function.comp_apply, he, he']
  by_cases h : w i.castSucc = w i.succ <;> simp [indicator, h]

theorem output_from_prefixChanges (word : Nat → Bool) (j : Nat) :
    word j = Bool.xor (word 0) (prefixChanges word j % 2 == 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prefixChanges_succ]
    by_cases h : word j = word (j + 1)
    · simpa [h] using ih
    · rw [ite_eq_right h]
      have hn : ((prefixChanges word j + 1) % 2 == 1) =
          !(prefixChanges word j % 2 == 1) := by
        apply Bool.eq_iff_iff.mpr
        simp
        omega
      rw [hn]
      generalize hj : word j = p at ih h
      generalize hnext : word (j + 1) = q at h ⊢
      generalize hbase : word 0 = b at ih ⊢
      generalize hpar : (prefixChanges word j % 2 == 1) = c at ih ⊢
      cases p <;> cases q <;> cases b <;> cases c <;> simp at ih h ⊢

theorem implement_prediction_word {n a r m : Nat} {G : SignedDAG n} {g : Transcript n → Bool}
    (bound : ∀ s : CompatibleSystem G, canonicalRank g s ≤ a)
    (w : Fin (a + 1) → Bool) (hw : wordChanges w + 1 ≤ balancedCapacity r m)
    (offset : Bool) :
    ∃ p : MonotoneBatchPlan (CompatibleSystem G) (fun x y => Below x.table y.table) r m,
      ∀ s, p.eval s = Bool.xor offset (w ⟨canonicalRank g s, Nat.lt_succ_of_le (bound s)⟩) := by
  let word := extendWord w
  let rank (s : CompatibleSystem G) := prefixChanges word (canonicalRank g s)
  let output (j : Nat) := Bool.xor offset (Bool.xor (word 0) (j % 2 == 1))
  have hr (x y : CompatibleSystem G) (h : Below x.table y.table) : rank x ≤ rank y :=
    prefixChanges_mono _ (canonicalRank_monotone g x y h)
  have hbound (s : CompatibleSystem G) : rank s ≤ wordChanges w := by
    rw [← prefixChanges_wordChanges]
    exact prefixChanges_mono _ (bound s)
  obtain ⟨p, hp⟩ := bounded_rank_search rank hr output (wordChanges w) r m hbound hw
  refine ⟨p, fun s => ?_⟩
  rw [hp]
  have he : word (canonicalRank g s) =
      w ⟨canonicalRank g s, Nat.lt_succ_of_le (bound s)⟩ := by
    simp [word, extendWord, Nat.lt_succ_of_le (bound s)]
  rw [← he]
  unfold output rank
  rw [← output_from_prefixChanges]

private theorem xor_equal_iff (x y z : Bool) : (Bool.xor x y = Bool.xor x z) ↔ y = z := by
  cases x <;> cases y <;> cases z <;> decide

private theorem xor_transpose (x y z : Bool) : (Bool.xor x y = z) ↔ y = Bool.xor x z := by
  cases x <;> cases y <;> cases z <;> decide

theorem lift_exact_word_success {n a r m draws wins : Nat} {G : SignedDAG n}
    {g : Transcript n → Bool} (hA : IsRank G g (topSystem n) a)
    (hw : ExactWordSuccess a (min a (balancedCapacity r m - 1)) draws wins) :
    ExactMonotoneSuccess G g r m draws wins := by
  let base := g (zeroTranscript n)
  let K := min a (balancedCapacity r m - 1)
  obtain ⟨states, hchain, hlevels, _, hvalue⟩ := ordered_rank_query_maps G g hA
  obtain ⟨⟨words, hword, hwins⟩, hmax⟩ := hw
  constructor
  · have hcap (d : Fin draws) : wordChanges (words d) + 1 ≤ balancedCapacity r m := by
      have ho := hword d
      change wordChanges (words d) ≤ K at ho
      have hb : K ≤ balancedCapacity r m - 1 := Nat.min_le_right _ _
      have hp := balancedCapacity_pos r m
      omega
    let H (d : Fin draws) := implement_prediction_word (fun s => (hvalue s).1) (words d) (hcap d) base
    let plans (d : Fin draws) := Classical.choose (H d)
    refine ⟨plans, fun s => ?_⟩
    let i : Fin (a + 1) := ⟨canonicalRank g s, Nat.lt_succ_of_le (hvalue s).1⟩
    rw [← hwins i]
    unfold planCorrect positionCorrect
    apply congrArg total
    funext d
    have hp := Classical.choose_spec (H d) s
    change (plans d).eval s = Bool.xor base (words d i) at hp
    rw [hp, (hvalue s).2]
    have he : (Bool.xor base (words d i) = Bool.xor base (canonicalRank g s % 2 == 1)) =
        (words d i = parityLabel i) := propext (xor_equal_iff _ _ _)
    rw [he]
  · intro samples plans correct hc
    let words (d : Fin samples) (i : Fin (a + 1)) := Bool.xor base ((plans d).eval (states i))
    apply hmax samples words correct
    · exact fun d => batch_prediction_changes (plans d) states hchain base
    · intro i
      have he : positionCorrect words i = planCorrect g plans (states i) := by
        unfold positionCorrect planCorrect
        apply congrArg total
        funext d
        rw [(hvalue (states i)).2, hlevels i]
        change indicator (Bool.xor base ((plans d).eval (states i)) = parityLabel i) 1 =
          indicator ((plans d).eval (states i) = Bool.xor base (parityLabel i)) 1
        rw [propext (xor_transpose _ _ _)]
      rw [he]
      exact hc (states i)

theorem exact_randomized_monotone {n a : Nat} {G : SignedDAG n} {g : Transcript n → Bool}
    (hA : IsRank G g (topSystem n) a) (r m : Nat) :
    let K := min a (balancedCapacity r m - 1)
    if a = 0 then ExactMonotoneSuccess G g r m 1 1
    else if (a - K) % 2 = 0 then ExactMonotoneSuccess G g r m a (a - (a - K) / 2)
    else ExactMonotoneSuccess G g r m (a + 1) (a + 1 - (a - K + 1) / 2) := by
  dsimp
  let K := min a (balancedCapacity r m - 1)
  by_cases h₀ : a = 0
  · subst a
    simp only [ite_true]
    exact lift_exact_word_success hA (exact_randomized_zero _)
  · rw [ite_eq_right h₀]
    have hword := exact_randomized_words a K (by omega) (Nat.min_le_left _ _)
    by_cases h : (a - K) % 2 = 0
    · rw [ite_eq_left h] at hword ⊢
      exact lift_exact_word_success hA hword
    · rw [ite_eq_right h] at hword ⊢
      exact lift_exact_word_success hA hword

end NPOracle
