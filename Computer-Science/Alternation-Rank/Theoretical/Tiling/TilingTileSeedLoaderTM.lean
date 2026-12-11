import Theoretical.Tiling.TilingTileSeedLoaderTMModel
import Theoretical.Machines.Core.StackCopyTM
import Theoretical.Tiling.TilingTileSeedRecipe
import Theoretical.Tiling.TilingTileSeedBounds

namespace NPOracle.GridTiling.TilingTileSeedLoaderTM

open Turing StateTransition TilingTileSeedRecipe

noncomputable section

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (x y : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step x (some y) n)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩

private theorem thenRun {x y z : Cfg} {p q : Nat} (a : RunsIn x y p) (b : RunsIn y z q) : RunsIn x z (p+q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q x y (some z) a b⟩

private theorem widen {x y : Cfg} {p q : Nat} (a : RunsIn x y p) (h : p ≤ q) : RunsIn x y q := by
  obtain ⟨a⟩ := a
  exact ⟨⟨a.toEvalsTo, a.steps_le_m.trans h⟩⟩

private theorem copy_slot {α : Type} [Fintype α] [Inhabited α]
    (p : StackPhaseLink.Phase (StackCopyTM.Alphabet α) StackCopyTM.Label (Option α) Alphabet Label Register)
    (injective : Function.Injective p.slot) (reg : ∀ r, p.load (p.save r) = r) (neutral : p.save none = {})
    (program : ∀ l, instructions (p.label l) = StackPhaseLink.code p (StackCopyTM.instructions l))
    (s : Tapes) (xs ys : List α)
    (sourceTape : s (p.slot .source) = StackPhaseLink.encodeTape p .source xs)
    (scratch : s (p.slot .scratch) = StackPhaseLink.encodeTape p .scratch [])
    (target : s (p.slot .target) = StackPhaseLink.encodeTape p .target ys) :
    RunsIn (ready (p.label .save) s)
      (ready p.stop (Function.update s (p.slot .target) (StackPhaseLink.encodeTape p .target (xs++ys))))
      (2*(xs.length+1)) := by
  have placed : StackPhaseLink.place p s (StackCopyTM.start xs ys).stk = s := by
    apply StackPhaseLink.place_agrees p injective
    · intro k
      cases k with
      | source => exact sourceTape
      | scratch => exact scratch
      | target => exact target
    · intro _ _
      rfl
  have updated : (StackCopyTM.final xs ys).stk = Function.update (StackCopyTM.start xs ys).stk .target (xs++ys) := by
    funext k
    cases k <;> rfl
  have copied := StackPhaseLink.embed_run p injective reg s StackCopyTM.instructions instructions program
    (StackCopyTM.run_copy xs ys)
  unfold StackPhaseLink.image at copied
  rw [updated, ← StackPhaseLink.place_update p injective, placed] at copied
  change RunsIn ⟨some (p.label .save), p.save none, s⟩
    ⟨some p.stop, p.save none, Function.update s (p.slot .target) (StackPhaseLink.encodeTape p .target (xs++ys))⟩ _ at copied
  rw [neutral] at copied
  exact copied

private theorem cast_append_restore {A B : Type} (h : A = B) (xs : List A) (ys : List B) :
    cast (congrArg List h) (xs ++ cast (congrArg List h.symm) ys) = cast (congrArg List h) xs ++ ys := by
  cases h
  rfl

private theorem held_update (f : Fields) (s : Tapes) (k : PayloadStack) (xs : List (TilingTilePayloadTM.Alphabet k))
    (h : held f s) : held f (Function.update s (.seed k) xs) := by
  obtain ⟨words, counts, corner, savedWord, savedCount⟩ := h
  exact ⟨fun b => words b, fun n => counts n, corner, savedWord, savedCount⟩

private def filled (f : Fields) (s : Tapes) (k : PayloadStack) : Tapes :=
  Function.update s (.seed k) ((recipe k).contents f ++ s (.seed k))

private theorem load_eq (j : Position) (h : j.val < bankSlots.length) (l : StackCopyTM.Label) :
    instructions (j,l) = loadTape j h l (recipe bankSlots[j.val]) := by
  exact dite_eq_left h

private theorem word_copy (f : Fields) (s : Tapes) (holds : held f s) (j : Position) (h : j.val < bankSlots.length)
    (source : WordSource) (cell : Bool = TilingTilePayloadTM.Alphabet bankSlots[j.val])
    (plan : recipe bankSlots[j.val] = .word source cell) :
    RunsIn (ready (j,.save) s) (ready (advance j h) (filled f s bankSlots[j.val])) (2*((f.word source).length+1)) := by
  let phase := wordPhase j h source cell
  have inj : Function.Injective phase.slot := by intro a b eq; cases a <;> cases b <;> cases eq <;> rfl
  let ys := cast (congrArg List cell.symm) (s (.seed bankSlots[j.val]))
  have target : s (phase.slot .target) = StackPhaseLink.encodeTape phase .target ys := by
    change s (.seed bankSlots[j.val]) = cast (congrArg List cell) (cast (congrArg List cell.symm) _)
    simp
  have program (l : StackCopyTM.Label) : instructions (phase.label l) =
      StackPhaseLink.code phase (StackCopyTM.instructions l) := by
    change instructions (j,l) = _
    rw [load_eq j h l, plan]
    rfl
  have run := copy_slot phase inj (fun _ => rfl) rfl program s (f.word source) ys (holds.1 source) holds.2.2.2.1 target
  change RunsIn (ready (j,.save) s)
    (ready (advance j h) (Function.update s (.seed bankSlots[j.val])
      (cast (congrArg List cell) (f.word source ++ cast (congrArg List cell.symm) (s (.seed bankSlots[j.val])))))) _ at run
  rw [cast_append_restore cell] at run
  simpa only [filled, plan, Seed.contents] using run

private theorem count_copy (f : Fields) (s : Tapes) (holds : held f s) (j : Position) (h : j.val < bankSlots.length)
    (source : CountSource) (cell : Unit = TilingTilePayloadTM.Alphabet bankSlots[j.val])
    (plan : recipe bankSlots[j.val] = .count source cell) :
    RunsIn (ready (j,.save) s) (ready (advance j h) (filled f s bankSlots[j.val])) (2*((f.count source).length+1)) := by
  let phase := countPhase j h source cell
  have inj : Function.Injective phase.slot := by intro a b eq; cases a <;> cases b <;> cases eq <;> rfl
  let ys := cast (congrArg List cell.symm) (s (.seed bankSlots[j.val]))
  have target : s (phase.slot .target) = StackPhaseLink.encodeTape phase .target ys := by
    change s (.seed bankSlots[j.val]) = cast (congrArg List cell) (cast (congrArg List cell.symm) _)
    simp
  have program (l : StackCopyTM.Label) : instructions (phase.label l) =
      StackPhaseLink.code phase (StackCopyTM.instructions l) := by
    change instructions (j,l) = _
    rw [load_eq j h l, plan]
    rfl
  have run := copy_slot phase inj (fun _ => rfl) rfl program s (f.count source) ys (holds.2.1 source) holds.2.2.2.2 target
  change RunsIn (ready (j,.save) s)
    (ready (advance j h) (Function.update s (.seed bankSlots[j.val])
      (cast (congrArg List cell) (f.count source ++ cast (congrArg List cell.symm) (s (.seed bankSlots[j.val])))))) _ at run
  rw [cast_append_restore cell] at run
  simpa only [filled, plan, Seed.contents] using run

private theorem scalar_step (f : Fields) (s : Tapes) (holds : held f s) (j : Position) (h : j.val < bankSlots.length)
    (v : Seed (TilingTilePayloadTM.Alphabet bankSlots[j.val])) (eq : recipe bankSlots[j.val] = v)
    (hs : match v with | .word .. | .count .. => False | _ => True) :
    step (ready (j,.save) s) = some (ready (advance j h) (filled f s bankSlots[j.val])) := by
  change some (TM2.stepAux (instructions (j,.save)) {} s) = _
  rw [load_eq j h .save, eq]
  cases v with
  | blank => simp [loadTape, jump, ready, TM2.stepAux, filled, eq, Seed.contents, Function.update_eq_self]
  | word _ _ => exact False.elim hs
  | count _ _ => exact False.elim hs
  | corner cell =>
    simp only [loadTape, TM2.stepAux, holds.2.2.1, List.head?_cons, Option.getD_some, jump, filled,
      eq, Seed.contents, List.singleton_append, ready]
  | bit b cell => simp only [loadTape, TM2.stepAux, jump, filled, eq, Seed.contents, List.singleton_append, ready]
  | positiveAtom cell => simp only [loadTape, TM2.stepAux, jump, filled, eq, Seed.contents, List.singleton_append, ready]

private theorem load_single (f : Fields) (s : Tapes) (holds : held f s) (j : Position) (h : j.val < bankSlots.length)
    (bound : Nat) (words : ∀ b, (f.word b).length ≤ bound) (counts : ∀ n, (f.count n).length ≤ bound) :
    RunsIn (ready (j,.save) s) (ready (advance j h) (filled f s bankSlots[j.val])) (2*(bound+1)) := by
  have unit : 1 ≤ 2*(bound+1) := by omega
  cases eq : recipe bankSlots[j.val] with
  | word b cell => exact widen (word_copy f s holds j h b cell eq) (Nat.mul_le_mul_left _ (Nat.succ_le_succ (words b)))
  | count n cell => exact widen (count_copy f s holds j h n cell eq) (Nat.mul_le_mul_left _ (Nat.succ_le_succ (counts n)))
  | blank => exact widen (one (scalar_step f s holds j h _ eq trivial)) unit
  | corner cell => exact widen (one (scalar_step f s holds j h _ eq trivial)) unit
  | bit b cell => exact widen (one (scalar_step f s holds j h _ eq trivial)) unit
  | positiveAtom cell => exact widen (one (scalar_step f s holds j h _ eq trivial)) unit

private def loaded (ks : List PayloadStack) (f : Fields) (s : Tapes) : Tapes
  | .seed k => if k ∈ ks then (recipe k).contents f ++ s (.seed k) else s (.seed k)
  | k => s k

private theorem loaded_cons (k : PayloadStack) (ks : List PayloadStack) (f : Fields) (s : Tapes) (fresh : k ∉ ks) :
    loaded ks f (filled f s k) = loaded (k::ks) f s := by
  funext t
  cases t with
  | seed i =>
    by_cases e : i = k
    · subst i
      simp [loaded, filled, fresh]
    · simp [loaded, filled, e]
  | _ => rfl

private theorem load_suffix (f : Fields) (s : Tapes) (holds : held f s) (j : Position) (bound : Nat)
    (words : ∀ b, (f.word b).length ≤ bound) (counts : ∀ n, (f.count n).length ≤ bound) :
    RunsIn (ready (j,.save) s) ⟨none, {}, loaded (bankSlots.drop j.val) f s⟩
      ((bankSlots.length-j.val)*(2*(bound+1))+1) := by
  by_cases within : j.val < bankSlots.length
  · let k := bankSlots[j.val]
    let next := (advance j within).1
    have fresh : k ∉ bankSlots.drop (j.val+1) := by
      have nh : (bankSlots.drop j.val).Nodup := (Finset.nodup_toList _).drop (i := j.val)
      rw [List.drop_eq_getElem_cons within] at nh
      exact (List.nodup_cons.mp nh).1
    have a := load_single f s holds j within bound words counts
    have after : held f (filled f s k) := held_update f s k _ holds
    have b := load_suffix f (filled f s k) after next bound words counts
    have r := thenRun a b
    change RunsIn _ ⟨none, {}, loaded (bankSlots.drop (j.val+1)) f (filled f s k)⟩ _ at r
    rw [loaded_cons k _ f s fresh, ← List.drop_eq_getElem_cons within] at r
    have clock_eq : bankSlots.length-j.val = 1+(bankSlots.length-(j.val+1)) := by omega
    rw [clock_eq, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    exact r
  · have done : j.val = bankSlots.length := by have := j.isLt; omega
    have terminal : step (ready (j,.save) s) = some ⟨none, {}, s⟩ := by
      change some (TM2.stepAux (instructions (j,.save)) {} s) = _
      simp [instructions, within, TM2.stepAux]
    have same : loaded [] f s = s := by funext k; cases k <;> simp [loaded]
    simpa [done, same] using one terminal
termination_by bankSlots.length-j.val
decreasing_by simp only [advance]; omega

/-- Populate every tape in the tile template from the finite collection of
fields, restoring source tapes and scratch space after each copy. -/
theorem run_load (f : Fields) (bound : Nat) (words : ∀ b, (f.word b).length ≤ bound) (counts : ∀ n, (f.count n).length ≤ bound) :
    Nonempty (EvalsToInTime machine.step (start f) (some (final f)) (timeBound bound)) := by
  have h : held f (initialTapes f) := ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩
  have r := load_suffix f (initialTapes f) h 0 bound words counts
  have out : loaded bankSlots f (initialTapes f) = finalTapes f := by
    funext k
    cases k with
    | seed k => simp [loaded, finalTapes, initialTapes, bankSlots, TilingTileRowsTM.bankSlots]
    | _ => rfl
  change RunsIn (start f) (final f) (timeBound bound)
  simpa only [Fin.val_zero, Nat.sub_zero, List.drop_zero, out, start, final, timeBound] using r

/-- The populated template has the exact initial tape of the original
single-tile compiler at each of its tape indices. -/
theorem output_template {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool)
    (k : PayloadStack) : (final (value T tile words)).stk (.seed k) = (TilingTilePayloadTM.start T tile words).stk k :=
  recipe_exact T tile words k

private def countSlot : CountSource → PayloadStack
  | .width => .legal (.inl .width)
  | .half h => .checks (.identity (.flags (.count h)))
  | .marker .real => .features (.realMark (.agreement (.atom .index)))
  | .marker (.presence m) => .features (.matching m (.presence (.agreement (.atom .index))))
  | .row m col => .features (.matching m (.row col .slot))
  | .identity => .checks (.identity (.stream .index))
  | .check m => .checks (.matching m (.checks (.stream .index)))

private theorem count_length {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool)
    (n : CountSource) : ((value T tile words).count n).length = ((final (value T tile words)).stk (.seed (countSlot n))).length := by
  cases n with
  | marker m => cases m <;> rfl
  | _ => rfl

private def wordSlot : WordSource → PayloadStack
  | .bound b => .legal (.inl (.word b))
  | .rule vertical => .checks (.matching (vertical,false) (.checks (.schedule (.pair .rules))))

private theorem word_length {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool)
    (b : WordSource) : ((value T tile words).word b).length = ((final (value T tile words)).stk (.seed (wordSlot b))).length := by
  cases b <;> rfl

/-- Filling the tile template from its prepared fields takes time linear
in the number of query slots. -/
theorem run_exact_template {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w) :
    Nonempty (EvalsToInTime machine.step (start (value T tile words)) (some (final (value T tile words)))
      (timeBound (queryCount w d))) ∧
    ∀ k, (final (value T tile words)).stk (.seed k) = (TilingTilePayloadTM.start T tile words).stk k := by
  refine ⟨run_load (value T tile words) (queryCount w d) ?_ ?_, output_template T tile words⟩
  · intro b
    rw [word_length, output_template]
    exact TilingTilePayloadTM.start_tape_length T tile words hlen _
  · intro n
    rw [count_length, output_template]
    exact TilingTilePayloadTM.start_tape_length T tile words hlen _

end

end NPOracle.GridTiling.TilingTileSeedLoaderTM
