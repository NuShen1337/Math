import Theoretical.Tiling.TilingLegalTMModel
import Theoretical.Tiling.TilingComparisonTM

namespace NPOracle.GridTiling.TilingLegalTM

open Turing StateTransition ThresholdEncoding

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (x y : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step x (some y) n)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {x y z : Cfg} {m n : Nat} (h : RunsIn x y m) (k : RunsIn y z n) :
    RunsIn x z (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step m n x y (some z) h k⟩

private theorem widen {x y : Cfg} {m n : Nat} (h : RunsIn x y m) (b : m ≤ n) : RunsIn x y n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans b⟩⟩

private def Tapes.setWord (s : Tapes) (c : Call) (word : List Bool) : Tapes :=
  { s with word := Function.update s.word c.bound word }

private def afterRestoreWord (c : Call) : Label :=
  if c.column then .copyWidth c else .compare c .start

private def emitted (s : Tapes) (bits : List Bool) : Tapes :=
  { s with reversed := bits.reverse ++ s.reversed }

private theorem emit_append (s : Tapes) (left right : List Bool) :
    emitted (emitted s left) right = emitted s (left ++ right) := by
  simp [emitted, List.reverse_append, List.append_assoc]

local macro "controller_step" : tactic =>
  `(tactic| simp [step, ready, config, controls, callee, instructions, jump, emit, readBit, readUnit,
    Tapes.setWord, StackBlockLink.stores, TM2.step, TM2.stepAux, Function.update,
    afterRestoreWord, Call.bound, Call.column, Call.next, Call.bridge, emitted, orPair, negTag,
    TilingComparisonTM.pairHeader, TilingComparisonTM.orHeader, TilingComparisonTM.trueBits, TilingFormulaEncoding.literal,
    TilingComparisonTM.andHeader, unary, List.replicate_succ] <;> congr <;> funext k <;>
    cases k with
      | inl k =>
        cases k with | word b => cases b <;> rfl | _ => rfl
      | inr k =>
        cases k with | bits b | count b => cases b <;> rfl | _ => rfl)

private theorem copy_word_step (c : Call) (s : Tapes) (x : Bool) (xs : List Bool) :
    step (ready (.copyWord c) (s.setWord c (x :: xs))) =
      some (ready (.copyWord c) ({ s with scratch := x :: s.scratch }.setWord c xs)) := by
  cases c <;> controller_step

private theorem copy_word_stop (c : Call) (s : Tapes) :
    step (ready (.copyWord c) (s.setWord c [])) =
      some (ready (.restoreWord c) (s.setWord c [])) := by cases c <;> controller_step

private theorem copy_word (c : Call) (s : Tapes) (xs : List Bool) :
    RunsIn (ready (.copyWord c) (s.setWord c xs))
      (ready (.restoreWord c) ({ s with scratch := xs.reverse ++ s.scratch }.setWord c []))
      (xs.length + 1) := by
  induction xs generalizing s with
  | nil => exact one (copy_word_stop c s)
  | cons x xs ih =>
    have h := thenRun (one (copy_word_step c s x xs)) (ih { s with scratch := x :: s.scratch })
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (xs.length + 1)] using h

private theorem restore_word_step (c : Call) (s : Tapes) (x : Bool) (xs raw : List Bool) :
    step (ready (.restoreWord c) { s with scratch := x :: xs } raw) =
      some (ready (.restoreWord c) ({ s with scratch := xs }.setWord c (x :: s.word c.bound)) (x :: raw)) := by
  cases c <;> controller_step

private theorem restore_word_stop (c : Call) (s : Tapes) (raw : List Bool) :
    step (ready (.restoreWord c) { s with scratch := [] } raw) =
      some (ready (afterRestoreWord c) { s with scratch := [] } raw) := by cases c <;> controller_step

private theorem restore_word (c : Call) (s : Tapes) (xs raw : List Bool) :
    RunsIn (ready (.restoreWord c) { s with scratch := xs } raw)
      (ready (afterRestoreWord c)
        ({ s with scratch := [] }.setWord c (xs.reverse ++ s.word c.bound)) (xs.reverse ++ raw))
      (xs.length + 1) := by
  induction xs generalizing s raw with
  | nil =>
    simpa [Tapes.setWord] using one (restore_word_stop c s raw)
  | cons x xs ih =>
    have h := thenRun (one (restore_word_step c s x xs raw)) (ih (s.setWord c (x :: s.word c.bound)) (x :: raw))
    simpa only [Tapes.setWord, Function.update_self, Function.update_idem, List.length_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append, Nat.add_comm 1 (xs.length + 1)] using h

private theorem load_word (c : Call) (s : Tapes) (h : s.scratch = []) :
    RunsIn (ready (.copyWord c) s) (ready (afterRestoreWord c) s (s.word c.bound)) (2 * ((s.word c.bound).length + 1)) := by
  have copy := copy_word c s (s.word c.bound)
  have restore := restore_word c (s.setWord c []) (s.word c.bound).reverse []
  simp only [h, Tapes.setWord, Function.update_eq_self, Function.update_self, Function.update_idem,
    List.reverse_reverse, List.append_nil, List.length_reverse] at copy restore
  cases s
  simp_all only
  rw [two_mul]
  exact thenRun copy restore

private theorem copy_width_step (c : Call) (s : Tapes) (raw : List Bool) (n base : Nat) :
    step (ready (.copyWidth c) { s with width := List.replicate (n + 1) () } raw base) =
      some (ready (.copyWidth c) { s with width := List.replicate n (), savedWidth := () :: s.savedWidth } raw
        (base + 1)) := by controller_step

private theorem copy_width_stop (c : Call) (s : Tapes) (raw : List Bool) (base : Nat) :
    step (ready (.copyWidth c) { s with width := [] } raw base) =
      some (ready (.restoreWidth c) { s with width := [] } raw base) := by controller_step

private theorem copy_width (c : Call) (s : Tapes) (raw : List Bool) (n base : Nat) :
    RunsIn (ready (.copyWidth c) { s with width := List.replicate n () } raw base)
      (ready (.restoreWidth c) { s with width := [], savedWidth := List.replicate n () ++ s.savedWidth } raw (base + n))
      (n + 1) := by
  induction n generalizing s base with
  | zero => exact one (copy_width_stop c s raw base)
  | succ n ih =>
    have h := thenRun (one (copy_width_step c s raw n base)) (ih { s with savedWidth := () :: s.savedWidth } (base + 1))
    have clock : 1 + (n + 1) = n + 1 + 1 := by omega
    have nextBase : base + 1 + n = base + (n + 1) := by omega
    simpa only [clock, nextBase, List.replicate_succ', List.append_assoc, List.singleton_append] using h

private theorem restore_width_step (c : Call) (s : Tapes) (raw : List Bool) (n base : Nat) :
    step (ready (.restoreWidth c) { s with savedWidth := List.replicate (n + 1) () } raw base) =
      some (ready (.restoreWidth c) { s with savedWidth := List.replicate n (), width := () :: s.width } raw base) := by
  controller_step

private theorem restore_width_stop (c : Call) (s : Tapes) (raw : List Bool) (base : Nat) :
    step (ready (.restoreWidth c) { s with savedWidth := [] } raw base) =
      some (ready (.compare c .start) { s with savedWidth := [] } raw base) := by controller_step

private theorem restore_width (c : Call) (s : Tapes) (raw : List Bool) (n base : Nat) :
    RunsIn (ready (.restoreWidth c) { s with savedWidth := List.replicate n () } raw base)
      (ready (.compare c .start) { s with savedWidth := [], width := List.replicate n () ++ s.width } raw base)
      (n + 1) := by
  induction n generalizing s with
  | zero => exact one (restore_width_stop c s raw base)
  | succ n ih =>
    have h := thenRun (one (restore_width_step c s raw n base)) (ih { s with width := () :: s.width })
    have clock : 1 + (n + 1) = n + 1 + 1 := by omega
    simpa only [clock, List.replicate_succ', List.append_assoc, List.singleton_append] using h

private theorem load_width (c : Call) (s : Tapes) (raw : List Bool) (n : Nat)
    (h : s.width = List.replicate n ()) (hs : s.savedWidth = []) :
    RunsIn (ready (.copyWidth c) s raw) (ready (.compare c .start) s raw n) (2 * (n + 1)) := by
  have a := copy_width c s raw n 0
  have b := restore_width c { s with width := [] } raw n n
  simp only [hs, List.append_nil, Nat.zero_add] at a b
  cases s
  simp_all only
  rw [two_mul]
  exact thenRun a b

private theorem comparison_phase (c : Call) (s : Tapes) (raw : List Bool) (base : Nat) :
    RunsIn (ready (.compare c .start) s raw base)
      (ready (.drain c) s raw base (TilingComparisonTM.comparisonBits base raw))
      (TilingComparisonTM.timeBound base raw.length) := by
  have embed := StackBlockLink.embed_run (.compare c) (.drain c) (controls s)
    TilingComparisonTM.instructions instructions (fun _ => rfl) (TilingComparisonTM.run_comparison base raw).1
  convert embed using 1 <;>
    simp only [ready, config, StackBlockLink.image, TilingComparisonTM.start, TilingComparisonTM.final,
      TilingComparisonTM.ready, TilingComparisonTM.config] <;>
      congr 1 <;> funext k <;>
    cases k with
    | inl k => rfl
    | inr k =>
      cases k with | bits b | count b => cases b <;> rfl | _ => rfl

private theorem drain_step (c : Call) (s : Tapes) (raw : List Bool) (base : Nat) (b : Bool) (out : List Bool) :
    step (ready (.drain c) s raw base (b :: out)) =
      some (ready (.drain c) { s with reversed := b :: s.reversed } raw base out) := by controller_step

private theorem drain_stop (c : Call) (s : Tapes) (raw : List Bool) (base : Nat) :
    step (ready (.drain c) s raw base) = some (ready (.clearRaw c) s raw base) := by controller_step

private theorem drain (c : Call) (s : Tapes) (raw : List Bool) (base : Nat) (out : List Bool) :
    RunsIn (ready (.drain c) s raw base out) (ready (.clearRaw c) (emitted s out) raw base)
      (out.length + 1) := by
  induction out generalizing s with
  | nil => exact one (drain_stop c s raw base)
  | cons b out ih =>
    have h := thenRun (one (drain_step c s raw base b out)) (ih { s with reversed := b :: s.reversed })
    simpa only [emitted, List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (out.length + 1)] using h

private theorem clear_raw_step (c : Call) (s : Tapes) (b : Bool) (raw : List Bool) (base : Nat) :
    step (ready (.clearRaw c) s (b :: raw) base) = some (ready (.clearRaw c) s raw base) := by controller_step

private theorem clear_raw_stop (c : Call) (s : Tapes) (base : Nat) :
    step (ready (.clearRaw c) s [] base) = some (ready (.clearBase c) s [] base) := by controller_step

private theorem clear_raw (c : Call) (s : Tapes) (raw : List Bool) (base : Nat) :
    RunsIn (ready (.clearRaw c) s raw base) (ready (.clearBase c) s [] base) (raw.length + 1) := by
  induction raw with
  | nil => exact one (clear_raw_stop c s base)
  | cons b raw ih =>
    simpa only [List.length_cons, Nat.add_comm 1 (raw.length + 1)] using
      thenRun (one (clear_raw_step c s b raw base)) ih

private theorem clear_base_step (c : Call) (s : Tapes) (base : Nat) :
    step (ready (.clearBase c) s [] (base + 1)) = some (ready (.clearBase c) s [] base) := by controller_step

private theorem clear_base_stop (c : Call) (s : Tapes) :
    step (ready (.clearBase c) s) = some (ready (.after c) s) := by controller_step

private theorem clear_base (c : Call) (s : Tapes) (base : Nat) :
    RunsIn (ready (.clearBase c) s [] base) (ready (.after c) s) (base + 1) := by
  induction base with
  | zero => exact one (clear_base_stop c s)
  | succ base ih =>
    simpa only [Nat.add_comm 1 (base + 1)] using thenRun (one (clear_base_step c s base)) ih

def callBits (c : Call) (w : Nat) (word : List Bool) : List Bool :=
  if c.bound == .one && w == 0 then TilingComparisonTM.trueBits
  else TilingComparisonTM.comparisonBits (if c.column then w else 0) word

private theorem prepare_step (c : Call) (s : Tapes) (w : Nat) (h : s.width = List.replicate w ()) :
    step (ready (.prepare c) s) = some
      (if c.bound == .one && w == 0 then ready (.after c) (emitted s TilingComparisonTM.trueBits)
        else ready (.copyWord c) s) := by
  have hs : { s with width := List.replicate w () } = s := by cases s; simp_all
  rw [← hs]
  cases w <;> cases c <;> controller_step

private theorem call_load (c : Call) (s : Tapes) (w : Nat) (hw : s.width = List.replicate w ())
    (hs : s.scratch = []) (hu : s.savedWidth = []) (hlen : (s.word c.bound).length = w) :
    RunsIn (ready (.copyWord c) s)
      (ready (.compare c .start) s (s.word c.bound) (if c.column then w else 0)) (4 * (w + 1)) := by
  have a := load_word c s hs
  rw [hlen] at a
  by_cases y : c.column = true
  · simp only [afterRestoreWord, y, ite_true] at a ⊢
    have b := load_width c s (s.word c.bound) w hw hu
    exact widen (thenRun a b) (by omega)
  · simp only [afterRestoreWord, y] at a ⊢
    exact widen a (by omega)

private theorem call_run (c : Call) (s : Tapes) (w : Nat) (hw : s.width = List.replicate w ())
    (hs : s.scratch = []) (hu : s.savedWidth = []) (hlen : (s.word c.bound).length = w) :
    RunsIn (ready (.prepare c) s) (ready (.after c) (emitted s (callBits c w (s.word c.bound))))
      (200 * (w + 1) ^ 3) := by
  have begin := prepare_step c s w hw
  by_cases h : (c.bound == .one && w == 0) = true
  · simp only [callBits, h, ite_true] at begin ⊢
    exact widen (one begin) (Nat.mul_pos (by decide) (by positivity))
  · simp only [callBits, h] at begin ⊢
    let base := if c.column then w else 0
    let raw := s.word c.bound
    let out := TilingComparisonTM.comparisonBits base raw
    have l := call_load c s w hw hs hu hlen
    have a := comparison_phase c s raw base
    have b := drain c s raw base out
    have t := clear_raw c (emitted s out) raw base
    have j := clear_base c (emitted s out) base
    refine widen (thenRun (one begin) (thenRun l (thenRun a (thenRun b (thenRun t j))))) ?_
    have hl := TilingComparisonTM.length_bound base raw
    change out.length ≤ raw.length + 4 + raw.length * (25 * (raw.length + 1) * (base + raw.length + 1)) at hl
    change raw.length = w at hlen
    have hb : base ≤ w := by unfold base; split <;> omega
    have ha : TilingComparisonTM.timeBound base raw.length ≤ (104 * (w + 1) ^ 3) := by
      rw [hlen, TilingComparisonTM.timeBound, show 104 * (w + 1) ^ 3 = 52 * (w + 1) ^ 2 * (2 * (w + 1)) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    have ht : raw.length * (25 * (raw.length + 1) * (base + raw.length + 1)) ≤ 50 * w * (w + 1) ^ 2 := by
      rw [hlen, show 50 * w * (w + 1)^2 = w * (25 * (w + 1) * (2 * (w + 1))) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    change 1 + (4 * (w + 1) + (TilingComparisonTM.timeBound base raw.length +
      (out.length + 1 + (raw.length + 1 + (base + 1))))) ≤ _
    have hout : out.length ≤ w + 4 + 50 * w * (w + 1) ^ 2 := by omega
    rw [hlen]
    rw [hlen] at ha
    nlinarith only [ha, hout, hb, Nat.zero_le (w ^ 2), Nat.zero_le (w ^ 3)]

/-- The comparison controller leaves its input words and counters in place
and appends the selected comparison to the reversed output stream. -/
theorem run_comparison_call (c : Call) (s : Tapes) (w : Nat) (hw : s.width = List.replicate w ())
    (hs : s.scratch = []) (hu : s.savedWidth = []) (hlen : (s.word c.bound).length = w) :
    Nonempty (EvalsToInTime machine.step (ready (.prepare c) s)
      (some (ready (.after c) { s with reversed := (callBits c w (s.word c.bound)).reverse ++ s.reversed }))
      (200 * (w + 1) ^ 3)) :=
  call_run c s w hw hs hu hlen

private theorem bridge_step (c c' : Call) (h : c.next = some c') (s : Tapes) :
    step (ready (.after c) s) = some (ready (.prepare c') (emitted s c.bridge)) := by
  cases c <;> cases c' <;> simp [Call.next] at h <;> controller_step

private def callNext (c : Call) (w : Nat) (s : Tapes) : Tapes :=
  emitted s (callBits c w (s.word c.bound) ++ c.bridge)

private theorem run_next (c c' : Call) (h : c.next = some c') (s : Tapes) (w : Nat)
    (hw : s.width = List.replicate w ()) (hs : s.scratch = []) (hu : s.savedWidth = [])
    (hlen : (s.word c.bound).length = w) :
    RunsIn (ready (.prepare c) s) (ready (.prepare c') (callNext c w s)) (200 * (w + 1) ^ 3 + 1) := by
  unfold callNext
  rw [← emit_append]
  exact thenRun (call_run c s w hw hs hu hlen) (one (bridge_step c c' h _))

private theorem close_step (s : Tapes) (b : Bool) (h : s.corner = [b]) :
    step (ready (.after .colLast) s) = some (ready .reverseOutput (emitted s (TilingFormulaEncoding.literal b))) := by
  have hs : { s with corner := [b] } = s := by cases s; simp_all
  rw [← hs]
  controller_step

private theorem reverse_step (s : Tapes) (b : Bool) (unread out : List Bool) :
    step (ready .reverseOutput { s with reversed := b :: unread, output := out }) =
      some (ready .reverseOutput { s with reversed := unread, output := b :: out }) := by controller_step

private theorem reverse_stop (s : Tapes) (out : List Bool) :
    step (ready .reverseOutput { s with reversed := [], output := out }) =
      some (config none { s with reversed := [], output := out } [] 0 []) := by controller_step

private theorem reverse_run (s : Tapes) (unread out : List Bool) :
    RunsIn (ready .reverseOutput { s with reversed := unread, output := out })
      (config none { s with reversed := [], output := unread.reverse ++ out } [] 0 []) (unread.length + 1) := by
  induction unread generalizing out with
  | nil => exact one (reverse_stop s out)
  | cons b unread ih =>
    have h := thenRun (one (reverse_step s b unread out)) (ih (b :: out))
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (unread.length + 1)] using h

theorem call_length (c : Call) (w : Nat) (word : List Bool) (h : word.length = w) :
    (callBits c w word).length ≤ w + 4 + 50 * w * (w + 1)^2 := by
  unfold callBits
  split
  · simp [TilingComparisonTM.trueBits]; omega
  · let b := if c.column then w else 0
    have hb : b ≤ w := by unfold b; split <;> omega
    have l := TilingComparisonTM.length_bound b word
    change (TilingComparisonTM.comparisonBits b word).length ≤ word.length + 4 +
      word.length * (25 * (word.length + 1) * (b + word.length + 1)) at l
    rw [h] at l
    refine l.trans (Nat.add_le_add_left ?_ _)
    rw [show 50 * w * (w + 1)^2 = w * (25 * (w + 1) * (2 * (w + 1))) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

private theorem result_length (w : Nat) (words : Bound → List Bool) (corner : Bool)
    (hw : ∀ c, (words c).length = w) :
    (result w words corner).length ≤ 60 + 6 * (w + 4 + 50 * w * (w + 1)^2) := by
  have a := call_length .rowInside w (words .side) (hw .side)
  have b := call_length .colInside w (words .side) (hw .side)
  have c := call_length .rowFirst w (words .one) (hw .one)
  have d := call_length .rowLast w (words .previous) (hw .previous)
  have e := call_length .colFirst w (words .one) (hw .one)
  have f := call_length .colLast w (words .previous) (hw .previous)
  change (TilingComparisonTM.pairHeader ++ TilingComparisonTM.pairHeader ++
    callBits .rowInside w (words .side) ++ callBits .colInside w (words .side) ++ Call.bridge .colInside ++
    callBits .rowFirst w (words .one) ++ Call.bridge .rowFirst ++
    callBits .rowLast w (words .previous) ++ Call.bridge .rowLast ++
    callBits .colFirst w (words .one) ++ Call.bridge .colFirst ++
    callBits .colLast w (words .previous) ++ TilingFormulaEncoding.literal corner).length ≤ _
  simp only [List.length_append, TilingComparisonTM.pairHeader, TilingComparisonTM.andHeader,
    List.length_cons, List.length_nil, unary_length, Call.bridge, orPair, TilingComparisonTM.orHeader,
    negTag, TilingFormulaEncoding.literal]
  omega

/-- All six comparison calls, gate prefixes, and output copying belong to one
finite machine. The side, previous side, and one-word tapes are preserved. -/
theorem run_legal (w : Nat) (words : Bound → List Bool) (isCorner : Bool)
    (hw : ∀ c, (words c).length = w) :
    Nonempty (EvalsToInTime machine.step (start w words isCorner)
      (some (final w words isCorner)) (timeBound w)) ∧ machine.step (final w words isCorner) = none := by
  let s := baseTapes w words isCorner
  let header := TilingComparisonTM.pairHeader ++ TilingComparisonTM.pairHeader
  let s₀ := emitted s header
  let s₁ := callNext .rowInside w s₀
  let s₂ := callNext .colInside w s₁
  let s₃ := callNext .rowFirst w s₂
  let s₄ := callNext .rowLast w s₃
  let s₅ := callNext .colFirst w s₄
  let s₆ := emitted s₅ (callBits .colLast w (words .previous))
  let s₇ := emitted s₆ (TilingFormulaEncoding.literal isCorner)
  have entry : step (start w words isCorner) = some (ready (.prepare .rowInside) s₀) := by
    unfold start s₀ header s
    controller_step
  have a := run_next .rowInside .colInside rfl s₀ w rfl rfl rfl (hw .side)
  have b := run_next .colInside .rowFirst rfl s₁ w rfl rfl rfl (hw .side)
  have c := run_next .rowFirst .rowLast rfl s₂ w rfl rfl rfl (hw .one)
  have d := run_next .rowLast .colFirst rfl s₃ w rfl rfl rfl (hw .previous)
  have e := run_next .colFirst .colLast rfl s₄ w rfl rfl rfl (hw .one)
  have f := call_run .colLast s₅ w rfl rfl rfl (hw .previous)
  have g := one (close_step s₆ isCorner rfl)
  have h := thenRun (one entry) (thenRun a (thenRun b (thenRun c (thenRun d (thenRun e (thenRun f g))))))
  have output : s₇.reversed = (result w words isCorner).reverse := by
    simp only [s₇, s₆, s₅, s₄, s₃, s₂, s₁, s₀, callNext, emit_append, header,
      Call.bridge, orPair, negTag, emitted, s, baseTapes, List.append_nil]
    unfold result callBits
    simp only [Call.bound, Call.column, Call.bridge, orPair, negTag, List.reverse_append, List.append_assoc]
  have out := reverse_run s (result w words isCorner).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at out
  have arranged : ready .reverseOutput s₇ = ready .reverseOutput { s with reversed := (result w words isCorner).reverse } := by
    rw [← output]
    rfl
  rw [arranged] at h
  have full := thenRun h out
  change RunsIn (start w words isCorner) (final w words isCorner) _ at full
  refine ⟨widen full ?_, rfl⟩
  unfold timeBound
  nlinarith only [result_length w words isCorner hw, Nat.zero_le (w ^ 2), Nat.zero_le (w ^ 3)]

private theorem both_bytes (p q : List Bool) :
    TilingFormulaEncoding.both p q = TilingComparisonTM.pairHeader ++ p ++ q := by
  simp [TilingFormulaEncoding.both, TilingFormulaEncoding.all, TilingComparisonTM.pairHeader,
    TilingComparisonTM.andHeader, List.finRange_succ, List.append_assoc]

private theorem either_bytes (p q : List Bool) :
    TilingFormulaEncoding.either p q = orPair ++ p ++ q := by
  simp [TilingFormulaEncoding.either, TilingFormulaEncoding.any, orPair,
    TilingComparisonTM.orHeader, List.finRange_succ, List.append_assoc]

private theorem neg_bytes (p : List Bool) : TilingFormulaEncoding.neg p = negTag ++ p := rfl

theorem call_encoding (c : Call) (w : Nat) (words : Bound → List Bool) (side : Nat)
    (h : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = side) (hp : readNat (words .previous) = side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    callBits c w (words c.bound) =
      TilingFormulaEncoding.comparison (if c.column then w else 0) w
        (match c.bound with | .side => side | .previous => side - 1 | .one => 1) := by
  unfold callBits
  generalize c.bound = k
  cases k with
  | side =>
    simp only [show (Bound.side == Bound.one) = false from rfl, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [TilingComparisonTM.comparison_of_word, h .side, hs]
  | previous =>
    simp only [show (Bound.previous == Bound.one) = false from rfl, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [TilingComparisonTM.comparison_of_word, h .previous, hp]
  | one =>
    cases w with
    | zero => simp [TilingFormulaEncoding.comparison, TilingFormulaEncoding.literal, TilingComparisonTM.trueBits]
    | succ w =>
      simp only [show (Bound.one == Bound.one) = true from rfl, Bool.true_and,
        show (w + 1 == 0) = false from rfl, Bool.false_eq_true, ite_false]
      rw [TilingComparisonTM.comparison_of_word, h .one, hone (Nat.succ_pos w)]

theorem result_eq_legal {w d : Nat} (T : Instance w d) (tile : Fin d) (words : Bound → List Bool)
    (h : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    result w words (tile == T.cornerTile) = TilingFormulaEncoding.legal T tile := by
  change TilingComparisonTM.pairHeader ++ TilingComparisonTM.pairHeader ++
    callBits .rowInside w (words (Call.bound .rowInside)) ++ callBits .colInside w (words (Call.bound .colInside)) ++
    Call.bridge .colInside ++ callBits .rowFirst w (words (Call.bound .rowFirst)) ++ Call.bridge .rowFirst ++
    callBits .rowLast w (words (Call.bound .rowLast)) ++ Call.bridge .rowLast ++
    callBits .colFirst w (words (Call.bound .colFirst)) ++ Call.bridge .colFirst ++
    callBits .colLast w (words (Call.bound .colLast)) ++ TilingFormulaEncoding.literal (tile == T.cornerTile) = _
  rw [call_encoding .rowInside w words T.side h hs hp hone, call_encoding .colInside w words T.side h hs hp hone,
    call_encoding .rowFirst w words T.side h hs hp hone, call_encoding .rowLast w words T.side h hs hp hone,
    call_encoding .colFirst w words T.side h hs hp hone, call_encoding .colLast w words T.side h hs hp hone]
  simp only [Call.bound, Call.column, Bool.false_eq_true,
    ite_false, ite_true, Call.bridge, TilingFormulaEncoding.legal, TilingFormulaEncoding.inside,
    TilingFormulaEncoding.border, both_bytes, either_bytes, neg_bytes, List.append_assoc]

/-- The run produces the legal-tile formula of the existing circuit generator,
given raw tapes for the three bound words and the tile's corner flag. -/
theorem run_encoded_legal {w d : Nat} (T : Instance w d) (tile : Fin d) (words : Bound → List Bool)
    (h : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start w words (tile == T.cornerTile)) (some c)
        (timeBound w)) ∧ machine.step c = none ∧
      c.stk (.inl .output) = TilingFormulaEncoding.legal T tile ∧
      (∀ k, c.stk (.inl (.word k)) = words k) := by
  obtain ⟨run, halt⟩ := run_legal w words (tile == T.cornerTile) h
  exact ⟨_, run, halt, result_eq_legal T tile words h hs hp hone, fun _ => rfl⟩

end NPOracle.GridTiling.TilingLegalTM
