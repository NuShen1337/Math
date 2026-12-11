import Theoretical.Hierarchy.Advice.AdaptiveParityFlattenModel
import Theoretical.Witness.WitnessProbability
import Mathlib.Data.Fin.Tuple.Basic

namespace NPOracle.AdaptiveParityFlatten

private theorem prefix_agrees {q : Nat} {width : Fin q → Nat} (program : Program q width)
    {k l : Nat} (hkl : k ≤ l) (hl : l ≤ q) (j : Fin k) :
    truthfulPrefix program l hl (j.castLE hkl) = truthfulPrefix program k (hkl.trans hl) j := by
  induction l generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    exact j.elim0
  | succ l ih =>
    by_cases hk : k ≤ l
    · have he : j.castLE hkl = (j.castLE hk).castSucc := Fin.ext rfl
      rw [he, truthfulPrefix, Fin.snoc_castSucc]
      exact ih hk (Nat.le_of_succ_le hl) j
    · have he : k = l + 1 := by omega
      subst k
      rfl

theorem truthful_consistent {q : Nat} {width : Fin q → Nat} (program : Program q width) :
    consistent program (truthfulReplies program) := by
  intro i
  have hi : (Fin.last i.val).castLE i.isLt = i := Fin.ext rfl
  have hp : past (truthfulReplies program) i = truthfulPrefix program i.val i.isLt.le := by
    funext j
    exact prefix_agrees program i.isLt.le le_rfl j
  rw [hp]
  change truthfulPrefix program q le_rfl i = _
  calc
    _ = truthfulPrefix program q le_rfl ((Fin.last i.val).castLE i.isLt) := congrArg _ hi.symm
    _ = _ := by rw [prefix_agrees program i.isLt le_rfl (Fin.last i.val), truthfulPrefix, Fin.snoc_last]

theorem consistent_unique {q : Nat} {width : Fin q → Nat} (program : Program q width) (guesses : Transcript q)
    (valid : consistent program guesses) : guesses = truthfulReplies program := by
  have eqAt (k : Nat) : ∀ hk : k < q, guesses ⟨k, hk⟩ = truthfulReplies program ⟨k, hk⟩ := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      rw [valid ⟨k, hk⟩, truthful_consistent program ⟨k, hk⟩]
      congr 1
      funext j
      exact ih j.val j.isLt (j.isLt.trans hk)
  exact funext fun i => eqAt i.val i.isLt

private theorem block_count {n : Nat} (accepts : Transcript n → Bool) (guess : Bool) :
    eventCount (Bool × Transcript n) (validBlock accepts guess) =
      eventCount (Transcript n) (fun x => accepts x = true) + (if guess then 0 else 1) := by
  classical
  let positives := {x : Transcript n // accepts x = true}
  let negatives := {x : Transcript n // guess = false ∧ x = zeros n}
  let e : {x : Bool × Transcript n // validBlock accepts guess x} ≃ negatives ⊕ positives :=
    { toFun := fun ⟨⟨b, x⟩, hx⟩ => by
        cases b
        · exact .inl ⟨x, by simpa only [validBlock, Bool.false_eq_true, ite_false] using hx⟩
        · exact .inr ⟨x, by simpa only [validBlock, ite_true] using hx⟩
      invFun := fun
        | .inl x => ⟨(false, x.val), by simpa only [validBlock, Bool.false_eq_true, ite_false] using x.property⟩
        | .inr x => ⟨(true, x.val), by simpa only [validBlock, ite_true] using x.property⟩
      left_inv := by rintro ⟨⟨b, x⟩, hx⟩; cases b <;> rfl
      right_inv := by intro x; cases x <;> rfl }
  rw [eventCount_card, eventCount_card, Nat.card_congr e, Nat.card_sum]
  change Nat.card negatives + Nat.card positives = Nat.card positives + _
  have hneg : Nat.card negatives = (if guess then 0 else 1) := by
    cases guess
    · let f : negatives ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨zeros n, rfl, rfl⟩
          left_inv := fun x => Subtype.ext x.property.2.symm
          right_inv := fun _ => rfl }
      rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_unit]
      rfl
    · have : IsEmpty negatives := ⟨fun b => by cases b.property.1⟩
      simp
  rw [hneg, Nat.add_comm]

private theorem block_count_mod {n : Nat} (accepts : Transcript n → Bool) (guess : Bool) :
    eventCount (Bool × Transcript n) (validBlock accepts guess) % 2 =
      if guess = ((eventCount (Transcript n) (fun x => accepts x = true)) % 2 == 1) then 1 else 0 := by
  rw [block_count]
  generalize eventCount (Transcript n) (fun x => accepts x = true) = m
  have hm : m % 2 < 2 := Nat.mod_lt _ (by decide)
  have hcases : m % 2 = 0 ∨ m % 2 = 1 := by omega
  cases guess <;> rcases hcases with h | h <;> simp [Nat.add_mod, h]

private theorem valid_table_count {q : Nat} {width : Fin q → Nat} (program : Program q width) (g : Transcript q) :
    eventCount (BlockWitnesses width) (fun w => ∀ i, validBlock (program.accepts i (past g i)) (g i) (w i)) =
      ∏ i, eventCount (Bool × Transcript (width i)) (validBlock (program.accepts i (past g i)) (g i)) := by
  classical
  let P (i : Fin q) := validBlock (program.accepts i (past g i)) (g i)
  let e : {w : BlockWitnesses width // ∀ i, P i (w i)} ≃ ((i : Fin q) → {w // P i w}) :=
    { toFun := fun w i => ⟨w.val i, w.property i⟩
      invFun := fun f => ⟨fun i => (f i).val, fun i => (f i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eventCount_card, Nat.card_congr e, Nat.card_pi]
  simp only [eventCount_card, P]

private theorem valid_table_mod {q : Nat} {width : Fin q → Nat} (program : Program q width) (g : Transcript q) :
    eventCount (BlockWitnesses width) (fun w => ∀ i, validBlock (program.accepts i (past g i)) (g i) (w i)) % 2 =
      @ite Nat (consistent program g) (Classical.propDecidable _) 1 0 := by
  classical
  rw [valid_table_count, Finset.prod_nat_mod]
  simp only [block_count_mod]
  change (∏ i, if g i = response program i (past g i) then 1 else 0) % 2 = _
  by_cases h : consistent program g
  · simp [h, show ∀ i, g i = response program i (past g i) from h]
  · have hb : ∃ i, g i ≠ response program i (past g i) := not_forall.mp h
    obtain ⟨i, hb⟩ := hb
    have hz : (∏ j, if g j = response program j (past g j) then 1 else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hb)
    simp [h, hz]

private theorem indicator_sum {Ω : Type} [Fintype Ω] (p : Ω → Prop) :
    (∑ x, indicator (p x) (1 : Nat)) = eventCount Ω p := by
  classical
  simp [indicator, eventCount]

private theorem flat_count {q : Nat} {width : Fin q → Nat} (program : Program q width) :
    eventCount (Transcript q × BlockWitnesses width) (flatAccepts program) =
      ∑ g : Transcript q, if program.output g then
        eventCount (BlockWitnesses width) (fun w => ∀ i, validBlock (program.accepts i (past g i)) (g i) (w i)) else 0 := by
  classical
  rw [← indicator_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : program.output g = true
  · simp only [flatAccepts, hg, true_and, ite_true, indicator_sum]
  · simp [flatAccepts, hg, indicator]

/-- One exact parity count simulates adaptive queries to parity witnesses.
The flattened witness consists of the reply history plus a selector and
the original inner-witness bits per query. An incorrect guessed reply
has even multiplicity, and exactly one history is consistent. -/
theorem adaptive_parity_flatten {q : Nat} {width : Fin q → Nat} (program : Program q width) :
    ((eventCount (Transcript q × BlockWitnesses width) (flatAccepts program)) % 2 == 1) =
      program.output (truthfulReplies program) := by
  classical
  rw [flat_count, Finset.sum_nat_mod]
  let trueHistory := truthfulReplies program
  have htrue : consistent program trueHistory := truthful_consistent program
  have unique (g : Transcript q) : consistent program g ↔ g = trueHistory :=
    ⟨consistent_unique program g, fun h => h ▸ truthful_consistent program⟩
  have eq (g : Transcript q) : ((if program.output g then
      eventCount (BlockWitnesses width) (fun w => ∀ i, validBlock (program.accepts i (past g i)) (g i) (w i)) else 0) % 2) =
      if g = trueHistory then (if program.output trueHistory then 1 else 0) else 0 := by
    by_cases hg : g = trueHistory
    · subst g
      by_cases h : program.output trueHistory = true <;> simp [h, valid_table_mod, htrue]
    · by_cases h : program.output g = true <;> simp [h, valid_table_mod, unique, hg]
  simp only [eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  cases program.output trueHistory <;> decide

end NPOracle.AdaptiveParityFlatten
