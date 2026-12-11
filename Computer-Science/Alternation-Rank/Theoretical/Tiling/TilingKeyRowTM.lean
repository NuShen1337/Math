import Theoretical.Tiling.TilingKeyRowTMModel
import Theoretical.Tiling.TilingKeyTestTM

namespace NPOracle.GridTiling.TilingKeyRowTM

open Turing StateTransition

abbrev Bank := (k : TilingKeyTestTM.Stack) → List (TilingKeyTestTM.Alphabet k)

private abbrev step (m : Matching) (col : Bool) : Cfg → Option Cfg := TM2.step (instructions m col)
private abbrev RunsIn (m : Matching) (col : Bool) (x y : Cfg) (n : Nat) : Prop :=
  Nonempty (EvalsToInTime (step m col) x (some y) n)

private theorem one {m : Matching} {col : Bool} {x y : Cfg} (h : step m col x = some y) :
    RunsIn m col x y 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {m : Matching} {col : Bool} {x y z : Cfg} {p q : Nat}
    (a : RunsIn m col x y p) (b : RunsIn m col y z q) : RunsIn m col x z (p+q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (step m col) p q x y (some z) a b⟩

private theorem widen {m : Matching} {col : Bool} {x y : Cfg} {p q : Nat}
    (a : RunsIn m col x y p) (b : p ≤ q) : RunsIn m col x y q := by
  obtain ⟨a⟩ := a
  exact ⟨⟨a.toEvalsTo, a.steps_le_m.trans b⟩⟩

private theorem splice_mem (k : FormulaSpliceTM.Stack) : k ∈ spliceSlots := by
  cases k with | argument f => cases f <;> decide | _ => decide

private theorem wire_mem (k : FormulaWireBlockTM.Stack) : k ∈ wireSlots := by cases k <;> decide

private theorem comparison_mem (k : TilingComparisonTM.Stack) : k ∈ comparisonSlots := by
  cases k with | bits j | count j => cases j <;> decide | _ => decide

private theorem legal_mem (k : TilingLegalTM.Stack) : k ∈ legalSlots := by
  cases k with
  | inr k => exact List.mem_append_right _ (List.mem_map_of_mem (comparison_mem k))
  | inl k => cases k with | word b => cases b <;> decide | _ => decide

private theorem edge_mem (k : TilingEdgeTM.Stack) : k ∈ edgeSlots := by
  cases k with
  | legal k => exact List.mem_append_left _ (List.mem_map_of_mem (legal_mem k))
  | parity k => cases k <;> decide

private theorem predecessor_mem (k : TilingPredecessorTM.Stack) : k ∈ predecessorSlots := by
  cases k with
  | borrow k => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (wire_mem k)))
  | atom k => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (wire_mem k)))
  | splice k => exact List.mem_append_right _ (List.mem_map_of_mem (splice_mem k))

private theorem address_mem (k : TilingKeyAddressTM.Stack) : k ∈ addressSlots := by
  cases k with
  | edge k => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (edge_mem k)))
  | previous k => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (predecessor_mem k)))
  | splice k => exact List.mem_append_right _ (List.mem_map_of_mem (splice_mem k))

private theorem input_mem (k : TilingKeyInputTM.Stack) : k ∈ inputSlots := by
  cases k with
  | key k => exact List.mem_append_right _ (List.mem_map_of_mem (address_mem k))
  | _ => decide

private theorem agreement_mem (k : TilingAgreementTM.Stack) : k ∈ agreementSlots := by
  cases k with
  | atom k => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (wire_mem k)))
  | splice k => exact List.mem_append_right _ (List.mem_map_of_mem (splice_mem k))
  | body => decide

private theorem bank_mem (k : TilingKeyTestTM.Stack) : k ∈ bankSlots := by
  cases k with
  | key k => exact List.mem_append_left _ (List.mem_map_of_mem (input_mem k))
  | agreement k => exact List.mem_append_right _ (List.mem_map_of_mem (agreement_mem k))

private def countValue (s : Work) : Count → List Unit
  | .width => s.width
  | .position => s.position
  | .slot => s.slot

private def countKey : Count → TilingKeyTestTM.Stack
  | .width => .key TilingKeyInputTM.width
  | .position => .key .position
  | .slot => .agreement (.atom .index)

private abbrev wordKey (b : TilingLegalTM.Bound) : TilingKeyTestTM.Stack :=
  .key (.key (.edge (.legal (.inl (.word b)))))

private def putCount (bank : Bank) (xs : List Unit) : Count → Bank
  | .width => Function.update bank (countKey .width) xs
  | .position => Function.update bank (countKey .position) xs
  | .slot => Function.update bank (countKey .slot) xs

private def getCount (bank : Bank) : Count → List Unit
  | .width => bank (countKey .width)
  | .position => bank (countKey .position)
  | .slot => bank (countKey .slot)

private def putWord (bank : Bank) (xs : List Bool) (b : TilingLegalTM.Bound) : Bank :=
  Function.update bank (wordKey b) xs

private theorem count_injective (c : Count) : Function.Injective (countPhase c).slot := by
  intro x y h
  cases c <;> cases x <;> cases y <;> cases h <;> rfl

private theorem word_injective (b : TilingLegalTM.Bound) : Function.Injective (wordPhase b).slot := by
  intro x y h
  cases x <;> cases y <;> cases h <;> rfl

private theorem image_count (c : Count) (s : Work) (bank : Bank) (l : Option StackCopyTM.Label)
    (out : List Unit) :
    StackPhaseLink.image (countPhase c) (tapes s bank) (StackCopyTM.config l (countValue s c) [] out) =
    ⟨some (l.elim (.afterCount c) (.copyCount c)), .inr (.inl none),
      tapes { s with savedCount := [] } (putCount bank out c)⟩ := by
  have h := StackPhaseLink.place_agrees (countPhase c) (count_injective c) (tapes s bank)
    (tapes { s with savedCount := [] } (putCount bank out c)) (StackCopyTM.config l (countValue s c) [] out).stk
    (fun k => by
      cases k with
      | target =>
        cases c <;> simp only [countPhase, Count.mapStack, Count.target, tapes, putCount] <;> rfl
      | _ => cases c <;> rfl) (fun k missing => by
      cases k with
      | bank j =>
        have ne : j ≠ countKey c := fun eq => missing ⟨.target, by subst j; cases c <;> rfl⟩
        cases c <;> exact Function.update_of_ne ne out bank
      | savedCount => exact False.elim (missing ⟨.scratch, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem image_word (b : TilingLegalTM.Bound) (s : Work) (bank : Bank) (l : Option StackCopyTM.Label)
    (out : List Bool) :
    StackPhaseLink.image (wordPhase b) (tapes s bank) (StackCopyTM.config l (s.words b) [] out) =
    ⟨some (l.elim (.afterWord b) (.copyWord b)), .inr (.inr (.inl none)),
      tapes { s with savedWord := [] } (putWord bank out b)⟩ := by
  have h := StackPhaseLink.place_agrees (wordPhase b) (word_injective b) (tapes s bank)
    (tapes { s with savedWord := [] } (putWord bank out b)) (StackCopyTM.config l (s.words b) [] out).stk
    (fun k => by
      cases k with
      | target => simp only [wordPhase, wordTarget, tapes, putWord, wordKey, Function.update_self]; rfl
      | _ => rfl) (fun k missing => by
      cases k with
      | bank j =>
        have ne : j ≠ wordKey b := fun eq => missing ⟨.target, by subst j; rfl⟩
        exact Function.update_of_ne ne out bank
      | savedWord => exact False.elim (missing ⟨.scratch, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem count_self (c : Count) (bank : Bank) : putCount bank (getCount bank c) c = bank := by
  cases c <;> simp [putCount, getCount]

private theorem copy_count (m : Matching) (col : Bool) (c : Count) (s : Work) (bank : Bank) (h : s.savedCount = []) :
    RunsIn m col ⟨some (.copyCount c .save), .inr (.inl none), tapes s bank⟩
      ⟨some (.afterCount c), .inr (.inl none), tapes s (putCount bank (countValue s c ++ getCount bank c) c)⟩
      (2*((countValue s c).length+1)) := by
  have a := StackPhaseLink.embed_run (countPhase c) (count_injective c) (fun _ => rfl)
    (tapes s bank) StackCopyTM.instructions (instructions m col) (fun _ => rfl)
    (StackCopyTM.run_copy (countValue s c) (getCount bank c))
  unfold StackCopyTM.start StackCopyTM.final at a
  rw [image_count, image_count, count_self] at a
  cases s
  simp_all only
  exact a

private theorem copy_word (m : Matching) (col : Bool) (b : TilingLegalTM.Bound) (s : Work) (bank : Bank)
    (h : s.savedWord = []) :
    RunsIn m col ⟨some (.copyWord b .save), .inr (.inr (.inl none)), tapes s bank⟩
      ⟨some (.afterWord b), .inr (.inr (.inl none)),
        tapes s (putWord bank (s.words b ++ bank (wordKey b)) b)⟩ (2*((s.words b).length+1)) := by
  have a := StackPhaseLink.embed_run (wordPhase b) (word_injective b) (fun _ => rfl)
    (tapes s bank) StackCopyTM.instructions (instructions m col) (fun _ => rfl)
    (StackCopyTM.run_copy (s.words b) (bank (wordKey b)))
  unfold StackCopyTM.start StackCopyTM.final at a
  rw [image_word, image_word] at a
  simp only [putWord, Function.update_eq_self] at a
  cases s
  simp_all only [putWord]
  exact a

private theorem update_bank (s : Work) (bank : Bank) (k : TilingKeyTestTM.Stack)
    (xs : List (TilingKeyTestTM.Alphabet k)) :
    Function.update (tapes s bank) (.bank k) xs = tapes s (Function.update bank k xs) := by
  funext j
  cases j with
  | bank j =>
    by_cases h : j = k
    · subst j
      simp [tapes]
    · have h' : Stack.bank j ≠ Stack.bank k := fun e => h (Stack.bank.inj e)
      simp [tapes, Function.update_of_ne h, Function.update_of_ne h']
  | _ => rfl

private abbrev cornerKey : TilingKeyTestTM.Stack := .key (.key (.edge (.legal (.inl .corner))))

private def seedConstants (bank : Bank) : Bank :=
  Function.update (Function.update (Function.update bank (.key (.key (.previous (.atom .mask)))) [some true])
    (.agreement (.atom .mask)) [some true]) cornerKey [false]

private theorem start_key (m : Matching) (col : Bool) (s : Work) (bank : Bank)
    (h₁ : bank (.key (.key (.previous (.atom .mask)))) = [])
    (h₂ : bank (.agreement (.atom .mask)) = []) (h₃ : bank cornerKey = []) :
    step m col ⟨some (.afterWord .one), .inr (.inr (.inl none)), tapes s bank⟩ =
      some ⟨some (.key (.key (.copyWidth m col))), .inl keyRegister, tapes s (seedConstants bank)⟩ := by
  simp only [step, TM2.step, instructions, beginKey, jump, TM2.stepAux, update_bank, seedConstants, tapes,
    h₁, Function.update_of_ne (by decide : TilingKeyTestTM.Stack.agreement (.atom .mask) ≠
      .key (.key (.previous (.atom .mask)))), h₂,
    Function.update_of_ne (by decide : cornerKey ≠ .agreement (.atom .mask)),
    Function.update_of_ne (by decide : cornerKey ≠ .key (.key (.previous (.atom .mask)))), h₃]

private def rawBank (_s : Work) : Bank := fun _ => []

private def seed₁ (s : Work) : Bank := putCount (rawBank s) s.width .width
private def seed₂ (s : Work) : Bank := putCount (seed₁ s) s.position .position
private def seed₃ (s : Work) : Bank := putCount (seed₂ s) s.slot .slot
private def seed₄ (s : Work) : Bank := putWord (seed₃ s) (s.words .side) .side
private def seed₅ (s : Work) : Bank := putWord (seed₄ s) (s.words .previous) .previous
private def seed₆ (s : Work) : Bank := putWord (seed₅ s) (s.words .one) .one

private theorem seed_eq {w : Nat} (m : Matching) (col : Bool) (pos : Fin w) (i : Nat) (s : Work)
    (hw : s.width = List.replicate w ()) (hp : s.position = List.replicate pos.val ())
    (hi : s.slot = List.replicate i ()) :
    seedConstants (seed₆ s) = (TilingKeyTestTM.start m col pos i s.words).stk := by
  funext k
  simp only [seedConstants, seed₆, seed₅, seed₄, seed₃, seed₂, seed₁, putWord, putCount, wordKey, countKey, hw, hp, hi]
  cases k with
  | key k =>
    cases k with
    | key k =>
      cases k with
      | edge k =>
        cases k with
        | legal k =>
          cases k with
          | inl k => cases k with | word b => cases b <;> rfl | _ => rfl
          | inr k => cases k with | bits b | count b => cases b <;> rfl | _ => rfl
        | parity k => cases k <;> rfl
      | previous k =>
        cases k with
        | atom k | borrow k => cases k <;> rfl
        | splice k => cases k with | argument f => cases f <;> rfl | _ => rfl
      | splice k => cases k with | argument f => cases f <;> rfl | _ => rfl
    | _ => rfl
  | agreement k =>
    cases k with
    | atom k => cases k <;> rfl
    | splice k => cases k with | argument f => cases f <;> rfl | _ => rfl
    | body => rfl

private def nextCfg (s : Work) : Cfg := ⟨some .next, clearRegister, tapes s (rawBank s)⟩

private theorem load_bank {w : Nat} (m : Matching) (col : Bool) (pos : Fin w) (i : Nat) (s : Work)
    (hw : s.width = List.replicate w ()) (hp : s.position = List.replicate pos.val ())
    (hi : s.slot = List.replicate i ()) (hs : s.savedCount = []) (hu : s.savedWord = [])
    (hmore : s.remaining ≠ []) (hlen : ∀ b, (s.words b).length = w) :
    RunsIn m col (nextCfg s)
      ⟨some (.key (.key (.copyWidth m col))), .inl keyRegister,
        tapes s (TilingKeyTestTM.start m col pos i s.words).stk⟩ (2*(5*w+i+6)+7) := by
  have a : step m col (nextCfg s) = some ⟨some (.copyCount .width .save), .inr (.inl none), tapes s (rawBank s)⟩ := by
    obtain ⟨width, position, slot, remaining, words, savedCount, savedWord, rev, output⟩ := s
    cases remaining with
    | nil => exact False.elim (hmore rfl)
    | cons x xs => rfl
  have b := copy_count m col .width s (rawBank s) hs
  have b₁ : step m col ⟨some (.afterCount .width), .inr (.inl none), tapes s (seed₁ s)⟩ =
      some ⟨some (.copyCount .position .save), .inr (.inl none), tapes s (seed₁ s)⟩ := rfl
  have c := copy_count m col .position s (seed₁ s) hs
  have c₁ : step m col ⟨some (.afterCount .position), .inr (.inl none), tapes s (seed₂ s)⟩ =
      some ⟨some (.copyCount .slot .save), .inr (.inl none), tapes s (seed₂ s)⟩ := rfl
  have d := copy_count m col .slot s (seed₂ s) hs
  have d₁ : step m col ⟨some (.afterCount .slot), .inr (.inl none), tapes s (seed₃ s)⟩ =
      some ⟨some (.copyWord .side .save), .inr (.inr (.inl none)), tapes s (seed₃ s)⟩ := rfl
  have e := copy_word m col .side s (seed₃ s) hu
  have e₁ : step m col ⟨some (.afterWord .side), .inr (.inr (.inl none)), tapes s (seed₄ s)⟩ =
      some ⟨some (.copyWord .previous .save), .inr (.inr (.inl none)), tapes s (seed₄ s)⟩ := rfl
  have f := copy_word m col .previous s (seed₄ s) hu
  have f₁ : step m col ⟨some (.afterWord .previous), .inr (.inr (.inl none)), tapes s (seed₅ s)⟩ =
      some ⟨some (.copyWord .one .save), .inr (.inr (.inl none)), tapes s (seed₅ s)⟩ := rfl
  have g := copy_word m col .one s (seed₅ s) hu
  have last := start_key m col s (seed₆ s) rfl rfl rfl
  rw [seed_eq m col pos i s hw hp hi] at last
  have bEq : putCount (rawBank s) (countValue s .width ++ getCount (rawBank s) .width) .width = seed₁ s := by
    change putCount (rawBank s) (s.width ++ []) .width = putCount (rawBank s) s.width .width
    rw [List.append_nil]
  have cEq : putCount (seed₁ s) (countValue s .position ++ getCount (seed₁ s) .position) .position = seed₂ s := by
    have zero : getCount (seed₁ s) .position = [] := rfl
    simp [countValue, zero, seed₂]
  have dEq : putCount (seed₂ s) (countValue s .slot ++ getCount (seed₂ s) .slot) .slot = seed₃ s := by
    have zero : getCount (seed₂ s) .slot = [] := rfl
    simp [countValue, zero, seed₃]
  have eEq : putWord (seed₃ s) (s.words .side ++ seed₃ s (wordKey .side)) .side = seed₄ s := by
    have zero : seed₃ s (wordKey .side) = [] := rfl
    simp [zero, seed₄]
  have fEq : putWord (seed₄ s) (s.words .previous ++ seed₄ s (wordKey .previous)) .previous = seed₅ s := by
    have zero : seed₄ s (wordKey .previous) = [] := rfl
    simp [zero, seed₅]
  have gEq : putWord (seed₅ s) (s.words .one ++ seed₅ s (wordKey .one)) .one = seed₆ s := by
    have zero : seed₅ s (wordKey .one) = [] := rfl
    simp [zero, seed₆]
  rw [bEq] at b
  rw [cEq] at c
  rw [dEq] at d
  rw [eEq] at e
  rw [fEq] at f
  rw [gEq] at g
  have all := thenRun g (one last)
  have all := thenRun f (thenRun (one f₁) all)
  have all := thenRun e (thenRun (one e₁) all)
  have all := thenRun d (thenRun (one d₁) all)
  have all := thenRun c (thenRun (one c₁) all)
  have all := thenRun (one a) (thenRun b (thenRun (one b₁) all))
  refine widen all ?_
  simp only [countValue, hw, hp, hi, List.length_replicate, hlen]
  have fit := pos.isLt
  omega

private theorem key_injective : Function.Injective keyPhase.slot := by intro x y h; cases h; rfl

private theorem image_key (s : Work) (bank : Bank) (k : TilingKeyTestTM.Cfg) :
    StackPhaseLink.image keyPhase (tapes s bank) k =
      ⟨some (k.l.elim .drain Label.key), .inl k.var, tapes s k.stk⟩ := by
  have h := StackPhaseLink.place_agrees keyPhase key_injective (tapes s bank) (tapes s k.stk)
    k.stk (fun _ => rfl) (fun j missing => by
      cases j with
      | bank j => exact False.elim (missing ⟨j, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem clear_injective : Function.Injective clearPhase.slot := by intro x y h; cases h; rfl

private theorem image_clear (s : Work) (bank : Bank) (k : StackClearTM.Cfg (Γ := TilingKeyTestTM.Alphabet) bankSlots) :
    StackPhaseLink.image clearPhase (tapes s bank) k =
      ⟨some (k.l.elim .advance Label.clear), .inr (.inr (.inr k.var)), tapes s k.stk⟩ := by
  have h := StackPhaseLink.place_agrees clearPhase clear_injective (tapes s bank) (tapes s k.stk)
    k.stk (fun _ => rfl) (fun j missing => by
      cases j with
      | bank j => exact False.elim (missing ⟨j, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem erased_bank (bank : Bank) :
    StackClearTM.erased (Γ := TilingKeyTestTM.Alphabet) bankSlots bank = fun _ => [] := by
  funext k
  simp [StackClearTM.erased, bank_mem]

private theorem update_reversed (s : Work) (bank : Bank) (xs : List Bool) :
    Function.update (tapes s bank) .reversed xs = tapes { s with reversed := xs } bank := by
  funext k
  cases k <;> rfl

private abbrev outputKey : TilingKeyTestTM.Stack := .agreement (.splice .output)

private def drainCfg (r : Register) (s : Work) (bank : Bank) : Cfg := ⟨some .drain, r, tapes s bank⟩

private theorem drain_cell (m : Matching) (col : Bool) (s : Work) (bank : Bank) (r : Register)
    (b : Bool) (xs : List Bool) :
    step m col (drainCfg r s (Function.update bank outputKey (b :: xs))) =
      some (drainCfg clearRegister { s with reversed := b :: s.reversed } (Function.update bank outputKey xs)) := by
  simp [step, drainCfg, instructions, readBit, keyOutput, savedBit, jump, TM2.step, TM2.stepAux,
    tapes, update_bank, update_reversed, Function.update_idem]
  rfl

private theorem drain_end (m : Matching) (col : Bool) (s : Work) (bank : Bank) (r : Register) :
    step m col (drainCfg r s (Function.update bank outputKey [])) =
      some ⟨some (.clear 0), clearRegister, tapes s (Function.update bank outputKey [])⟩ := by
  simp [step, drainCfg, instructions, readBit, keyOutput, savedBit, jump, TM2.step, TM2.stepAux, tapes, update_bank]

private theorem drain_run (m : Matching) (col : Bool) (s : Work) (bank : Bank) (r : Register) (xs : List Bool) :
    RunsIn m col (drainCfg r s (Function.update bank outputKey xs))
      ⟨some (.clear 0), clearRegister,
        tapes { s with reversed := xs.reverse ++ s.reversed } (Function.update bank outputKey [])⟩
      (xs.length+1) := by
  induction xs generalizing s r with
  | nil => exact one (drain_end m col s bank r)
  | cons b xs ih =>
    have h := thenRun (one (drain_cell m col s bank r b xs)) (ih { s with reversed := b :: s.reversed } clearRegister)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length+1)] using h

private theorem bound_update (bank : Bank) (k : TilingKeyTestTM.Stack) (xs : List (TilingKeyTestTM.Alphabet k))
    (n : Nat) (h : ∀ j, (bank j).length ≤ n) (hx : xs.length ≤ n) (j : TilingKeyTestTM.Stack) :
    (Function.update bank k xs j).length ≤ n := by
  by_cases e : j = k
  · subst j
    simpa using hx
  · simpa [Function.update_of_ne e] using h j

private theorem seed_bound {w : Nat} (m : Matching) (col : Bool) (pos : Fin w) (i cap : Nat) (s : Work)
    (hw : s.width = List.replicate w ()) (hp : s.position = List.replicate pos.val ())
    (hi : s.slot = List.replicate i ()) (hlen : ∀ b, (s.words b).length = w) (h : i ≤ cap) :
    ∀ k, ((TilingKeyTestTM.start m col pos i s.words).stk k).length ≤ w+cap+2 := by
  rw [← seed_eq m col pos i s hw hp hi]
  have zero : ∀ j, ((rawBank s) j).length ≤ w+cap+2 := by simp [rawBank]
  have fit := pos.isLt
  have hw' : s.width.length ≤ w+cap+2 := by rw [hw, List.length_replicate]; omega
  have hp' : s.position.length ≤ w+cap+2 := by rw [hp, List.length_replicate]; omega
  have hi' : s.slot.length ≤ w+cap+2 := by rw [hi, List.length_replicate]; omega
  have hword (b : TilingLegalTM.Bound) : (s.words b).length ≤ w+cap+2 := by rw [hlen]; omega
  have hsingle : 1 ≤ w+cap+2 := by omega
  unfold seedConstants seed₆ seed₅ seed₄ seed₃ seed₂ seed₁ putWord putCount
  refine bound_update _ _ _ _ (bound_update _ _ _ _ (bound_update _ _ _ _
    (bound_update _ _ _ _ (bound_update _ _ _ _ (bound_update _ _ _ _
      (bound_update _ _ _ _ (bound_update _ _ _ _ (bound_update _ _ _ _ zero ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  all_goals first | exact hw' | exact hp' | exact hi' | exact hword _ | exact hsingle

private theorem clear_run (m : Matching) (col : Bool) (s : Work) (bank : Bank) (b : Nat)
    (h : ∀ k, (bank k).length ≤ b) :
    RunsIn m col ⟨some (.clear 0), clearRegister, tapes s bank⟩
      ⟨some .advance, clearRegister, tapes s (rawBank s)⟩ (bankSlots.length*(b+1)+1) := by
  have localRun := StackClearTM.run_clear bankSlots (.key .position) outputKey bank b h
  change Nonempty (EvalsToInTime (TM2.step (StackClearTM.instructions bankSlots))
    (StackClearTM.ready bankSlots 0 bank) (some (StackClearTM.final bankSlots bank)) _) at localRun
  have c := StackPhaseLink.embed_run clearPhase clear_injective (fun _ => rfl)
    (tapes s bank) (StackClearTM.instructions bankSlots) (instructions m col) (fun _ => rfl) localRun
  unfold StackClearTM.ready StackClearTM.final at c
  rw [image_clear, image_clear, erased_bank] at c
  exact c

private def advanced (s : Work) : Work :=
  { s with remaining := s.remaining.tail, position := () :: s.position, slot := () :: s.slot }

private theorem advance_step (m : Matching) (col : Bool) (s : Work) :
    step m col ⟨some .advance, clearRegister, tapes s (rawBank s)⟩ = some (nextCfg (advanced s)) := by
  simp [step, instructions, nextCfg, advanced, tapes, jump, TM2.step, TM2.stepAux, Function.update]
  funext k
  cases k <;> rfl

private theorem time_mono (w i cap : Nat) (h : i ≤ cap) :
    TilingKeyTestTM.timeBound w i ≤ TilingKeyTestTM.timeBound w cap := by
  unfold TilingKeyTestTM.timeBound TilingAgreementTM.timeBound
  omega

private theorem iterate_key {w : Nat} (m : Matching) (col : Bool) (pos : Fin w) (i cap : Nat) (s : Work)
    (hw : s.width = List.replicate w ()) (hp : s.position = List.replicate pos.val ())
    (hi : s.slot = List.replicate i ()) (hs : s.savedCount = []) (hu : s.savedWord = [])
    (hmore : s.remaining ≠ []) (hlen : ∀ b, (s.words b).length = w) (cap_i : i ≤ cap) :
    RunsIn m col (nextCfg s) (nextCfg (advanced { s with reversed :=
      (TilingFormulaEncoding.agree (TilingFormulaEncoding.wire i)
        (TilingKeyAddressTM.result m col pos s.words)).reverse ++ s.reversed })) (iterationBound w cap) ∧
      (TilingFormulaEncoding.agree (TilingFormulaEncoding.wire i)
        (TilingKeyAddressTM.result m col pos s.words)).length ≤ bankBound w cap := by
  obtain ⟨last, core, halt, out⟩ := TilingKeyTestTM.run_key_test m col pos i s.words hlen
  change TilingKeyTestTM.Cfg at last
  have hstop : last.l = none := by
    obtain ⟨l, r, t⟩ := last
    cases l with | none => rfl | some l => cases halt
  have prep := load_bank m col pos i s hw hp hi hs hu hmore hlen
  have key := StackPhaseLink.embed_run keyPhase key_injective (fun _ => rfl)
    (tapes s (rawBank s)) TilingKeyTestTM.instructions (instructions m col) (fun _ => rfl) core
  rw [image_key, image_key, hstop] at key
  let bits := last.stk outputKey
  let work := { s with reversed := bits.reverse ++ s.reversed }
  have drain := drain_run m col s last.stk (.inl last.var) bits
  simp only [bits, Function.update_eq_self] at drain
  have bound (k : TilingKeyTestTM.Stack) : (last.stk k).length ≤ bankBound w cap := by
    have initial := seed_bound m col pos i cap s hw hp hi hlen cap_i k
    have h := StackRunSize.length_after_run TilingKeyTestTM.machine core k
    have clock := Nat.mul_le_mul_right (StackRunSize.machineBound TilingKeyTestTM.machine) (time_mono w i cap cap_i)
    unfold bankBound
    exact h.trans (Nat.add_le_add initial clock)
  have scrub := clear_run m col work (Function.update last.stk outputKey []) (bankBound w cap)
    (bound_update last.stk outputKey [] _ bound (by simp))
  have run := thenRun prep (thenRun key (thenRun drain (thenRun scrub (one (advance_step m col work)))))
  change RunsIn m col _ (nextCfg (advanced { s with reversed := bits.reverse ++ s.reversed })) _ at run
  rw [show bits = _ from out] at run
  refine ⟨widen run ?_, ?_⟩
  · have max := bound outputKey
    have clock := time_mono w i cap cap_i
    unfold iterationBound
    omega
  · have max := bound outputKey
    rw [out] at max
    exact max

private def finishCfg (s : Work) : Cfg := ⟨some .finish, clearRegister, tapes s (rawBank s)⟩

private theorem next_empty (m : Matching) (col : Bool) (s : Work) (h : s.remaining = []) :
    step m col (nextCfg s) = some (finishCfg s) := by
  simp [step, nextCfg, finishCfg, instructions, jump, TM2.step, TM2.stepAux, tapes, h]

def piece {w : Nat} (m : Matching) (col : Bool) (q : Nat) (words : TilingLegalTM.Bound → List Bool)
    (pos : Fin w) : List Bool :=
  TilingFormulaEncoding.agree (TilingFormulaEncoding.wire (q+pos.val)) (TilingKeyAddressTM.result m col pos words)

def rowResult (w : Nat) (m : Matching) (col : Bool) (q : Nat) (words : TilingLegalTM.Bound → List Bool) : List Bool :=
  (List.finRange w).flatMap (piece m col q words)

private def suffix {w : Nat} (m : Matching) (col : Bool) (q : Nat) (words : TilingLegalTM.Bound → List Bool)
    (pos : Nat) : List Bool := ((List.finRange w).drop pos).flatMap (piece m col q words)

private theorem suffix_cons {w : Nat} (m : Matching) (col : Bool) (q : Nat) (words : TilingLegalTM.Bound → List Bool)
    (pos : Nat) (h : pos < w) :
    suffix (w := w) m col q words pos = piece m col q words ⟨pos, h⟩ ++ suffix (w := w) m col q words (pos+1) := by
  unfold suffix
  rw [List.drop_eq_getElem_cons (by simpa using h), List.flatMap_cons]
  simp only [List.getElem_finRange]
  rfl

private theorem loop_run {w : Nat} (m : Matching) (col : Bool) (q pos : Nat) (s : Work) (hpw : pos ≤ w)
    (hw : s.width = List.replicate w ()) (hp : s.position = List.replicate pos ())
    (hi : s.slot = List.replicate (q+pos) ()) (hr : s.remaining = List.replicate (w-pos) ())
    (hs : s.savedCount = []) (hu : s.savedWord = []) (hlen : ∀ b, (s.words b).length = w) :
    ∃ f, RunsIn m col (nextCfg s) (finishCfg f) ((w-pos)*iterationBound w (q+w)+1) ∧
      f.reversed = (suffix (w := w) m col q s.words pos).reverse ++ s.reversed ∧ f.output = s.output ∧
      (suffix (w := w) m col q s.words pos).length ≤ (w-pos)*bankBound w (q+w) := by
  by_cases lt : pos < w
  · let j : Fin w := ⟨pos, lt⟩
    let bits := piece m col q s.words j
    let after := advanced { s with reversed := bits.reverse ++ s.reversed }
    have remaining : s.remaining ≠ [] := by rw [hr]; simp; omega
    have cap : q+pos ≤ q+w := by omega
    obtain ⟨a, len⟩ := iterate_key m col j (q+pos) (q+w) s hw hp hi hs hu remaining hlen cap
    have after_pos : after.position = List.replicate (pos+1) () := by simp [after, advanced, hp, List.replicate_succ]
    have after_slot : after.slot = List.replicate (q+(pos+1)) () := by
      simp [after, advanced, hi, ← Nat.add_assoc, List.replicate_succ]
    have count : w-pos = (w-(pos+1))+1 := by omega
    have after_left : after.remaining = List.replicate (w-(pos+1)) () := by
      simp [after, advanced, hr, count, List.replicate_succ]
    obtain ⟨f, b, reversed, out, len'⟩ := loop_run m col q (pos+1) after (by omega) hw after_pos after_slot after_left hs hu hlen
    have run := thenRun a b
    refine ⟨f, ?_, ?_, out, ?_⟩
    · have time : iterationBound w (q+w) + ((w-(pos+1))*iterationBound w (q+w)+1) =
          (w-pos)*iterationBound w (q+w)+1 := by rw [count, Nat.add_mul, Nat.one_mul]; omega
      rwa [time] at run
    · rw [reversed, suffix_cons m col q s.words pos lt]
      simp [after, advanced, bits, j, List.reverse_append, List.append_assoc]
    · rw [suffix_cons m col q s.words pos lt, List.length_append, count, Nat.add_mul, Nat.one_mul]
      exact (Nat.add_le_add len len').trans_eq (Nat.add_comm _ _)
  · have last : pos = w := by omega
    subst pos
    have rem : s.remaining = [] := by simpa using hr
    have no_keys : suffix (w := w) m col q s.words w = [] := by
      unfold suffix
      simp only [show List.drop w (List.finRange w) = [] from List.drop_eq_nil_of_le (by simp), List.flatMap_nil]
    refine ⟨s, ?_, ?_, rfl, ?_⟩
    · simpa using one (next_empty m col s rem)
    · simp [no_keys]
    · simp [no_keys]
termination_by w-pos

private theorem finish_cell (m : Matching) (col : Bool) (s : Work) (b : Bool) (xs out : List Bool) :
    step m col (finishCfg { s with reversed := b :: xs, output := out }) =
      some (finishCfg { s with reversed := xs, output := b :: out }) := by
  simp [step, finishCfg, instructions, readBit, savedBit, jump, TM2.step, TM2.stepAux, tapes, Function.update]
  funext k
  cases k <;> rfl

private theorem finish_end (m : Matching) (col : Bool) (s : Work) :
    step m col (finishCfg { s with reversed := [] }) =
      some ⟨none, clearRegister, tapes { s with reversed := [] } (rawBank s)⟩ := by
  simp [step, finishCfg, instructions, readBit, savedBit, TM2.step, TM2.stepAux, tapes, Function.update]
  funext k
  cases k <;> rfl

private theorem finish_run (m : Matching) (col : Bool) (s : Work) (xs out : List Bool) :
    RunsIn m col (finishCfg { s with reversed := xs, output := out })
      ⟨none, clearRegister, tapes { s with reversed := [], output := xs.reverse ++ out } (rawBank s)⟩ (xs.length+1) := by
  induction xs generalizing out with
  | nil => exact one (finish_end m col { s with output := out })
  | cons b xs ih =>
    have h := thenRun (one (finish_cell m col s b xs out)) (ih (b :: out))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length+1)] using h

/-- Iterate over every coordinate of one axis on a fixed finite machine.
Each call starts with an independently verified load and ends by erasing
the same finite set of work tapes before advancing the unary counters. -/
theorem run_key_row (m : Matching) (col : Bool) (w q : Nat) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ b, (words b).length = w) :
    ∃ last, Nonempty (EvalsToInTime (machine m col).step (start w q words) (some last) (timeBound w q)) ∧
      (machine m col).step last = none ∧ last.stk .output = rowResult w m col q words := by
  let s : Work := { width := List.replicate w (), remaining := List.replicate w (), slot := List.replicate q (), words }
  obtain ⟨f, run, rev, out, len⟩ := loop_run m col q 0 s (Nat.zero_le _) rfl rfl (by simp [s]) (by simp [s]) rfl rfl hlen
  have r : f.reversed = (rowResult w m col q words).reverse := by simpa [s, suffix, rowResult] using rev
  have o : f.output = [] := out
  have h : finishCfg f = finishCfg { f with reversed := (rowResult w m col q words).reverse, output := [] } := by
    rw [← r, ← o]
  rw [h] at run
  have last := finish_run m col f (rowResult w m col q words).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at last
  refine ⟨_, widen (thenRun run last) ?_, rfl, rfl⟩
  have len' : (rowResult w m col q words).length ≤ w * bankBound w (q+w) := by simpa [s, suffix, rowResult] using len
  simp only [timeBound, Nat.sub_zero]
  omega

theorem slotWire_eq {w : Nat} (d : Nat) (m : Matching) (col : Bool) (pos : Fin w) :
    TilingKeyTestTM.slotWire d m col pos = firstKeyWire w m col + pos.val := by
  have a : (TilingKeyAddressTM.address col pos).val = TilingKeyAddressTM.indexBase w col + pos.val := by
    cases col <;> simp [TilingKeyAddressTM.address, TilingKeyAddressTM.indexBase, -Fin.natAdd_eq_addNat]
  unfold TilingKeyTestTM.slotWire firstKeyWire
  change w+w+1+(1+(1+(TilingKeyAddressTM.address col pos).val + (1+(w+w))*(matchingSlots m).val)) = _
  rw [a, Nat.mul_comm (1+(w+w))]
  omega

theorem run_encoded_key_row {w d : Nat} (T : Instance w d) (m : Matching) (col : Bool)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : ThresholdEncoding.readNat (words .side) = T.side) (hp : ThresholdEncoding.readNat (words .previous) = T.side - 1)
    (hone : 0 < w → ThresholdEncoding.readNat (words .one) = 1) :
    ∃ last, Nonempty (EvalsToInTime (machine m col).step (start w (firstKeyWire w m col) words)
      (some last) (timeBound w (firstKeyWire w m col))) ∧ (machine m col).step last = none ∧
        last.stk .output = (List.finRange w).flatMap (fun pos =>
          TilingFormulaEncoding.featureTests T (TilingKeyTestTM.slot d m col pos)) := by
  obtain ⟨last, run, halted, out⟩ := run_key_row m col w (firstKeyWire w m col) words hlen
  refine ⟨last, run, halted, out.trans ?_⟩
  unfold rowResult
  apply List.flatMap_congr
  intro j _
  unfold piece
  rw [← slotWire_eq d m col j, TilingKeyAddressTM.result_eq_key_address T m col j words hlen hs hp hone]
  unfold TilingFormulaEncoding.featureTests TilingKeyTestTM.slot
  rw [Equiv.symm_apply_apply]
  rfl

end NPOracle.GridTiling.TilingKeyRowTM
