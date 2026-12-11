import Theoretical.Tiling.TilingTileAdvanceTMModel

namespace NPOracle.GridTiling.TilingTileAdvanceTM

open Turing StateTransition


private theorem corner_next (a b : Nat) :
    ((List.replicate (b-a) ()).head?.isSome && (List.replicate (b-a) ()).tail.head?.isNone) = (a+1 == b) := by
  by_cases e : b-a = 0
  · have neq : a+1 ≠ b := by omega
    simp [e, neq]
  · obtain ⟨n, hn⟩ : ∃ n, b-a = n+1 := ⟨b-a-1, by omega⟩
    cases n with
    | zero =>
      have eq : a+1 = b := by omega
      simp [hn, eq]
    | succ n =>
      have neq : a+1 ≠ b := by omega
      simp [hn, List.replicate_succ, neq]

private theorem countdown (a b : Nat) :
    (List.replicate (b-a) ()).tail = List.replicate (b-(a+1)) () := by
  rw [show b-(a+1) = (b-a)-1 by omega]
  cases b-a <;> rfl

private theorem update_seed (seed : TilingTilePayloadTM.Tapes) (n c : List Unit) (k : PayloadStack)
    (xs : List (TilingTilePayloadTM.Alphabet k)) :
    Function.update (store seed n c) (.seed k) xs = store (Function.update seed k xs) n c := by
  funext j
  cases j with
  | seed j =>
    by_cases h : j = k
    · subst j
      simp only [Function.update_self, store]
    · have diff : Stack.seed j ≠ Stack.seed k := fun e => h (Stack.seed.inj e)
      simp only [Function.update_of_ne diff, store, Function.update_of_ne h]
  | _ => rfl

private theorem update_remaining (seed : TilingTilePayloadTM.Tapes) (n c rest : List Unit) :
    Function.update (store seed n c) .remaining rest = store seed rest c := by
  funext k
  cases k <;> rfl

private theorem update_countdown (seed : TilingTilePayloadTM.Tapes) (n c rest : List Unit) :
    Function.update (store seed n c) .untilCorner rest = store seed n rest := by
  funext k
  cases k <;> rfl

private def unitCell (m : Option Matching) : TilingTilePayloadTM.Alphabet (testCount m .before) :=
  cast (by cases m <;> rfl) ()

private def bump (seed : TilingTilePayloadTM.Tapes) (m : Option Matching) : TilingTilePayloadTM.Tapes :=
  Function.update (Function.update seed (testCount m .after) (seed (testCount m .after)).tail)
    (testCount m .before) (unitCell m :: seed (testCount m .before))

private theorem distinct_half (m n : Option Matching) : testCount m .before ≠ testCount n .after := by
  cases m <;> cases n <;> simp [testCount]

private theorem count_injective (h : Half) : Function.Injective (fun m => testCount m h) := by
  intro a b eq
  cases a <;> cases b <;> simp_all [testCount]

private theorem increment_aux (m : Option Matching) (p : Code) (r : Register) (seed : TilingTilePayloadTM.Tapes)
    (n c : List Unit) :
    TM2.stepAux (increment m p) r (store seed n c) = TM2.stepAux p r (store (bump seed m) n c) := by
  simp only [increment, TM2.stepAux, store, update_seed, bump, Function.update_of_ne (distinct_half m m)]
  rfl

private theorem increments_aux (ms : List (Option Matching)) (p : Code) (r : Register)
    (seed : TilingTilePayloadTM.Tapes) (n c : List Unit) :
    TM2.stepAux (ms.foldr increment p) r (store seed n c) =
      TM2.stepAux p r (store (ms.foldl bump seed) n c) := by
  induction ms generalizing seed with
  | nil => rfl
  | cons m ms ih => simpa only [List.foldl_cons, List.foldr_cons, increment_aux] using ih (bump seed m)

private theorem bump_other (seed : TilingTilePayloadTM.Tapes) (m : Option Matching) (k : PayloadStack)
    (ha : k ≠ testCount m .after) (hb : k ≠ testCount m .before) : bump seed m k = seed k := by
  simp only [bump, Function.update_of_ne ha, Function.update_of_ne hb]

private theorem fold_other (ms : List (Option Matching)) (seed : TilingTilePayloadTM.Tapes) (k : PayloadStack)
    (ha : ∀ m ∈ ms, k ≠ testCount m .after) (hb : ∀ m ∈ ms, k ≠ testCount m .before) :
    ms.foldl bump seed k = seed k := by
  induction ms generalizing seed with
  | nil => rfl
  | cons m ms ih =>
    rw [List.foldl_cons, ih _ (fun m hm => ha m (List.mem_cons_of_mem _ hm)) (fun m hm => hb m (List.mem_cons_of_mem _ hm))]
    exact bump_other seed m k (ha m List.mem_cons_self) (hb m List.mem_cons_self)

private def adjusted (seed : TilingTilePayloadTM.Tapes) (m : Option Matching) (h : Half) :
    List (TilingTilePayloadTM.Alphabet (testCount m h)) :=
  match h with
  | .before => unitCell m :: seed (testCount m .before)
  | .after => (seed (testCount m .after)).tail

private theorem bump_same (seed : TilingTilePayloadTM.Tapes) (m : Option Matching) (h : Half) :
    bump seed m (testCount m h) = adjusted seed m h := by
  cases h with
  | before => simp only [bump, adjusted, Function.update_self]
  | after => simp only [bump, adjusted, Function.update_of_ne (Ne.symm (distinct_half m m)), Function.update_self]

private theorem counter_for_other (m n : Option Matching) (h₁ h₂ : Half) (e : m ≠ n) :
    testCount m h₁ ≠ testCount n h₂ := by
  cases h₁ <;> cases h₂
  · exact fun p => e (count_injective .before p)
  · exact distinct_half m n
  · exact (distinct_half n m).symm
  · exact fun p => e (count_injective .after p)

private theorem fold_count (ms : List (Option Matching)) (seed : TilingTilePayloadTM.Tapes) (m : Option Matching)
    (h : Half) (unique : ms.Nodup) (member : m ∈ ms) : ms.foldl bump seed (testCount m h) = adjusted seed m h := by
  induction ms generalizing seed with
  | nil => simp at member
  | cons a rest ih =>
    obtain ⟨notMember, distinct⟩ := List.nodup_cons.mp unique
    rw [List.foldl_cons]
    rcases List.mem_cons.mp member with he | ht
    · subst a
      rw [fold_other _ _ _ (fun n hn => counter_for_other m n h .after (fun he => notMember (he.symm ▸ hn)))
        (fun n hn => counter_for_other m n h .before (fun he => notMember (he.symm ▸ hn)))]
      exact bump_same seed m h
    · have ne : m ≠ a := fun he => notMember (he ▸ ht)
      have eq := bump_other seed a (testCount m h) (counter_for_other m a h .after ne) (counter_for_other m a h .before ne)
      rw [ih _ distinct ht]
      cases h <;> simp only [adjusted, eq]

private def nextSeed (seed : TilingTilePayloadTM.Tapes) (corner : Bool) : TilingTilePayloadTM.Tapes
  | .legal (.inl .corner) => corner :: (seed cornerSlot).tail
  | .checks (.identity (.flags (.count .before))) => () :: seed (testCount none .before)
  | .checks (.identity (.flags (.count .after))) => (seed (testCount none .after)).tail
  | .checks (.matching m (.checks (.schedule (.flags (.count .before))))) => () :: seed (testCount (some m) .before)
  | .checks (.matching m (.checks (.schedule (.flags (.count .after))))) => (seed (testCount (some m) .after)).tail
  | k => seed k

private def closeCorner (seed : TilingTilePayloadTM.Tapes) (corner : Bool) : TilingTilePayloadTM.Tapes :=
  Function.update seed cornerSlot (corner :: (seed cornerSlot).tail)

private theorem corner_distinct (m : Option Matching) (h : Half) : cornerSlot ≠ testCount m h := by
  cases m <;> simp [cornerSlot, testCount]

private theorem final_counter (seed : TilingTilePayloadTM.Tapes) (corner : Bool) (m : Option Matching) (h : Half) :
    closeCorner (countBanks.foldl bump seed) corner (testCount m h) = adjusted seed m h := by
  rw [closeCorner, Function.update_of_ne (corner_distinct m h).symm, fold_count]
  · decide
  · cases m with
    | none => simp [countBanks]
    | some m =>
      obtain ⟨a,b⟩ := m
      cases a <;> cases b <;> decide

private theorem final_other (seed : TilingTilePayloadTM.Tapes) (corner : Bool) (k : PayloadStack) (hc : k ≠ cornerSlot)
    (ha : ∀ m ∈ countBanks, k ≠ testCount m .after) (hb : ∀ m ∈ countBanks, k ≠ testCount m .before) :
    closeCorner (countBanks.foldl bump seed) corner k = seed k := by
  rw [closeCorner, Function.update_of_ne hc, fold_other _ _ _ ha hb]

local macro "unchanged_slot" : tactic =>
  `(tactic| (refine (final_other _ _ _ ?_ ?_ ?_).trans ?_
             · simp [cornerSlot]
             · intro m _; cases m <;> simp [testCount]
             · intro m _; cases m <;> simp [testCount]
             · rfl))

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
private theorem nextSeed_fold (seed : TilingTilePayloadTM.Tapes) (corner : Bool) :
    closeCorner (countBanks.foldl bump seed) corner = nextSeed seed corner := by
  funext k
  cases k with
  | legal k => cases k with
    | inl k => cases k with
      | corner =>
        change closeCorner (countBanks.foldl bump seed) corner cornerSlot = _
        simp only [closeCorner, Function.update_self]
        rw [fold_other _ _ _ (fun m _ => corner_distinct m .after) (fun m _ => corner_distinct m .before)]
        rfl
      | _ => unchanged_slot
    | _ => unchanged_slot
  | checks k => cases k with
    | identity k => cases k with
      | flags k => cases k with
        | count h => cases h <;> exact final_counter seed corner none _
        | _ => unchanged_slot
      | _ => unchanged_slot
    | matching m k => cases k with
      | checks k => cases k with
        | schedule k => cases k with
          | flags k => cases k with
            | count h => cases h <;> exact final_counter seed corner (some m) _
            | _ => unchanged_slot
          | _ => unchanged_slot
        | _ => unchanged_slot
      | _ => unchanged_slot
    | _ => unchanged_slot
  | _ => unchanged_slot

private theorem nextSeed_start {w d : Nat} (T : Instance w d) (tile : Fin d) (h : tile.val+1 < d)
    (words : TilingLegalTM.Bound → List Bool) :
    nextSeed (TilingTilePayloadTM.start T tile words).stk (tile.val+1 == T.cornerTile.val) =
      (TilingTilePayloadTM.start T ⟨tile.val+1,h⟩ words).stk := by
  have after : d-tile.val-1 = (d-(tile.val+1)-1)+1 := by omega
  funext k
  cases k with
  | legal k => cases k with
    | inl k => cases k <;> rfl
    | inr k => rfl
  | checks k => cases k with
    | identity k => cases k with
      | flags k => cases k with
        | count h =>
          cases h
          · rfl
          · change (List.replicate (d-tile.val-1) ()).tail = _
            rw [after]
            rfl
        | _ => rfl
      | _ => rfl
    | matching m k => cases k with
      | checks k => cases k with
        | schedule k => cases k with
          | flags k => cases k with
            | count h =>
              cases h
              · rfl
              · change (List.replicate (d-tile.val-1) ()).tail = _
                rw [after]
                rfl
            | _ => rfl
          | pair k => cases k <;> rfl
        | stream k => cases k <;> rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

private theorem step_seed (seed : TilingTilePayloadTM.Tapes) (remaining untilCorner : Nat) :
    machine.step (config (some ()) {} seed (remaining+1) untilCorner) = some (config none
      { advanced := true, counted := (List.replicate untilCorner ()).head?.isSome,
        corner := (List.replicate untilCorner ()).head?.isSome && (List.replicate untilCorner ()).tail.head?.isNone }
      (nextSeed seed ((List.replicate untilCorner ()).head?.isSome && (List.replicate untilCorner ()).tail.head?.isNone))
      remaining (untilCorner-1)) := by
  have tail : (List.replicate untilCorner ()).tail = List.replicate (untilCorner-1) () := by
    cases untilCorner <;> rfl
  change TM2.step instructions _ = _
  simp only [config, store, instructions, TM2.step, TM2.stepAux, List.replicate_succ, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, update_remaining, update_countdown, updateCounts, increments_aux,
    replaceCorner, update_seed, Function.update_self, Function.update_idem, tail]
  congr 2
  exact congrArg (fun s => store s (List.replicate remaining ()) (List.replicate (untilCorner-1) ())) (nextSeed_fold _ _)

/-- Advance the template by one tile, retaining all static word, rule, and
wire-index fields. The instruction reads the corner from a unary countdown. -/
theorem step_next_tile {w d : Nat} (T : Instance w d) (tile : Fin d) (h : tile.val+1 < d)
    (words : TilingLegalTM.Bound → List Bool) :
    machine.step (origin T tile words) = some (config none
      { advanced := true, counted := tile.val < T.cornerTile.val, corner := tile.val+1 == T.cornerTile.val }
      (TilingTilePayloadTM.start T ⟨tile.val+1,h⟩ words).stk (d-(tile.val+1)-1) (T.cornerTile.val-(tile.val+1))) := by
  have hRemaining : d-tile.val-1 = (d-(tile.val+1)-1)+1 := by omega
  have counted : (List.replicate (T.cornerTile.val-tile.val) ()).head?.isSome = decide (tile.val < T.cornerTile.val) := by
    generalize he : T.cornerTile.val-tile.val = n
    cases n with
    | zero =>
      have hn : ¬tile.val < T.cornerTile.val := by omega
      simp [hn]
    | succ n =>
      have hn : tile.val < T.cornerTile.val := by omega
      simp [List.replicate_succ, hn]
  unfold origin
  rw [hRemaining, step_seed, corner_next, nextSeed_start T tile h words, counted]
  congr 2

/-- The advance phase halts with the last template intact after its remaining
counter is exhausted. -/
theorem step_final_tile {w d : Nat} (T : Instance w d) (tile : Fin d) (h : tile.val+1 = d)
    (words : TilingLegalTM.Bound → List Bool) :
    machine.step (origin T tile words) = some (config none {}
      (TilingTilePayloadTM.start T tile words).stk 0 (T.cornerTile.val-tile.val)) := by
  have remaining : d-tile.val-1 = 0 := by omega
  unfold origin
  rw [remaining]
  change TM2.step instructions _ = _
  simp only [config, instructions, TM2.step, TM2.stepAux, store, List.replicate_zero, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, update_remaining]

end NPOracle.GridTiling.TilingTileAdvanceTM
