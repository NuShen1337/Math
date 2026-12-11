import Theoretical.Tiling.TilingSideTMModel
import Theoretical.Machines.Core.BinaryWord

namespace NPOracle.GridTiling.TilingSideTM

open Turing StateTransition BinaryWord

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (a b : Cfg) (time : Nat) : Prop := Nonempty (EvalsToInTime step a (some b) time)

private theorem one {a b : Cfg} (h : step a = some b) : RunsIn a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {a b c : Cfg} {p q : Nat} (h : RunsIn a b p) (k : RunsIn b c q) :
    RunsIn a c (p + q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q a b (some c) h k⟩

private theorem widen {a b : Cfg} {p q : Nat} (h : RunsIn a b p) (hp : p ≤ q) : RunsIn a b q := by
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans hp⟩⟩

local macro "side_step" : tactic =>
  `(tactic| simp [step, ready, config, instructions, readBit, writeSideDigit, writeSumDigit,
    jump, clear, TM2.step, TM2.stepAux, Function.update, List.replicate_succ] <;>
    congr <;> funext k <;> cases k <;> rfl)

private def copies (word : List Bool) (s : Tapes) : Tapes :=
  { s with
    side := word ++ s.side
    width := List.replicate word.length true ++ s.width
    predecessorInput := word ++ s.predecessorInput
    factor := word ++ s.factor
    multiplier := word ++ s.multiplier }

private theorem copies_append (xs ys : List Bool) (s : Tapes) :
    copies xs (copies ys s) = copies (xs ++ ys) s := by
  simp only [copies, List.length_append, List.replicate_add, List.append_assoc]

private theorem strip_zero (s : Tapes) :
    step (ready .stripSide { s with raw := false :: s.raw }) = some (ready .stripSide s) := by side_step

private theorem strip_one (s : Tapes) :
    step (ready .stripSide { s with raw := true :: s.raw }) = some (ready .copySide (copies [true] s)) := by
  unfold copies
  side_step

private theorem copy_bit (s : Tapes) (b : Bool) :
    step (ready .copySide { s with raw := b :: s.raw }) = some (ready .copySide (copies [b] s)) := by
  unfold copies
  side_step

private theorem side_end (l : Label) (s : Tapes) (h : l = .stripSide ∨ l = .copySide) :
    step (ready l { s with raw := [] }) = some (ready .digit { s with raw := [] }) := by
  rcases h with rfl | rfl <;> side_step

private theorem strip_run (zeros : Nat) (s : Tapes) :
    RunsIn (ready .stripSide { s with raw := List.replicate zeros false ++ s.raw }) (ready .stripSide s) zeros := by
  induction zeros with
  | zero => exact ⟨EvalsToInTime.refl step _⟩
  | succ zeros ih =>
    simpa only [List.replicate_succ, List.cons_append, Nat.add_comm 1 zeros] using!
      thenRun (one (strip_zero { s with raw := List.replicate zeros false ++ s.raw })) ih

private theorem copy_run (bits : List Bool) (s : Tapes) :
    RunsIn (ready .copySide { s with raw := bits ++ s.raw }) (ready .copySide (copies bits.reverse s)) bits.length := by
  induction bits generalizing s with
  | nil => simpa [copies] using (show RunsIn (ready .copySide s) _ 0 from ⟨EvalsToInTime.refl step _⟩)
  | cons b bits ih =>
    have first := one (copy_bit { s with raw := bits ++ s.raw } b)
    have later := ih (copies [b] s)
    exact (by
      simpa only [copies_append, List.reverse_cons, List.cons_append, List.length_cons, Nat.add_comm 1 bits.length] using!
        thenRun first later)

private theorem copy_raw (bits : List Bool) :
    RunsIn (ready .stripSide { raw := bits }) (ready .digit (copies (trim bits).reverse {})) (bits.length + 1) := by
  obtain ⟨zeros, core, split, good⟩ := leading_zeros bits
  rw [split, trim_prefix]
  have first := strip_run zeros { raw := core }
  rcases good with rfl | ⟨tail, rfl⟩
  · simpa only [List.length_append, List.length_replicate, List.length_nil, Nat.add_zero,
      copies, trim, List.reverse_nil, List.nil_append, List.replicate_zero] using!
      thenRun first (one (side_end .stripSide {} (Or.inl rfl)))
  · have second := one (strip_one { raw := tail })
    have third := copy_run tail (copies [true] {})
    have last := one (side_end .copySide (copies (tail.reverse ++ [true]) {}) (Or.inr rfl))
    have entry : { copies [true] {} with raw := tail ++ (copies [true] {}).raw } =
        copies [true] { raw := tail } := by simp [copies]
    rw [entry] at third
    have rest := thenRun second third
    rw [copies_append] at rest
    have all := thenRun first (thenRun rest last)
    simpa only [trim, List.reverse_cons, List.length_append, List.length_replicate, List.length_cons,
      Nat.add_comm 1 tail.length, Nat.add_assoc] using! all

private def addition (carry : Bool) (factor acc : List Bool) (s : Tapes) : Cfg :=
  config (some .add) { clear with carry } { s with factor, accumulator := acc }

private def saved (factor acc : List Bool) (carry : Bool) (s : Tapes) : Tapes :=
  { s with
    savedFactor := factor.take 1 ++ s.savedFactor
    reversedSum := sumBit (factor.headD false) (acc.headD false) carry :: s.reversedSum }

private theorem add_bit (a b : List Bool) (c : Bool) (s : Tapes) (h : 0 < max a.length b.length) :
    step (addition c a b s) = some
      (addition (carryBit (a.headD false) (b.headD false) c) a.tail b.tail (saved a b c s)) := by
  cases a <;> cases b
  · simp at h
  all_goals unfold addition saved; side_step

private theorem add_end (carry : Bool) (s : Tapes) :
    step (addition carry [] [] s) =
      some (ready .restoreFactor { s with
        factor := [], accumulator := [],
        reversedSum := (if carry then [true] else []) ++ s.reversedSum }) := by
  cases carry <;> unfold addition <;> side_step

private theorem add_pass (a b : List Bool) (carry : Bool) (s : Tapes) {n : Nat}
    (hn : max a.length b.length = n) :
    RunsIn (addition carry a b s) (ready .restoreFactor { s with
      factor := [], accumulator := [], savedFactor := a.reverse ++ s.savedFactor,
      reversedSum := (addDigits n carry a b).reverse ++ s.reversedSum }) (n + 1) := by
  induction n generalizing a b carry s with
  | zero =>
    have ha : a = [] := List.length_eq_zero_iff.mp (by omega)
    have hb : b = [] := List.length_eq_zero_iff.mp (by omega)
    subst a b
    cases carry
    · exact one (add_end false s)
    · exact one (add_end true s)
  | succ n ih =>
    have tail : max a.tail.length b.tail.length = n := by simp only [List.length_tail]; omega
    have first := one (add_bit a b carry s (by omega))
    have next := ih a.tail b.tail (carryBit (a.headD false) (b.headD false) carry) (saved a b carry s) tail
    have stored : a.tail.reverse ++ (a.take 1 ++ s.savedFactor) = a.reverse ++ s.savedFactor := by
      cases a <;> simp [List.reverse_cons, List.append_assoc]
    have all := thenRun first next
    simpa only [saved, stored, addDigits, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (n + 1)] using! all

private theorem restore_bit (s : Tapes) (b : Bool) :
    step (ready .restoreFactor { s with savedFactor := b :: s.savedFactor }) =
      some (ready .restoreFactor { s with factor := b :: s.factor }) := by side_step

private theorem restore_end (s : Tapes) :
    step (ready .restoreFactor { s with savedFactor := [] }) =
      some (ready .reverseSum { s with savedFactor := [], factor := false :: s.factor }) := by side_step

private theorem restore_factor (word : List Bool) (s : Tapes) :
    RunsIn (ready .restoreFactor { s with savedFactor := word }) (ready .reverseSum
      { s with savedFactor := [], factor := false :: (word.reverse ++ s.factor) }) (word.length + 1) := by
  induction word generalizing s with
  | nil => exact one (restore_end s)
  | cons b word ih =>
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (word.length + 1)] using!
      thenRun (one (restore_bit { s with savedFactor := word } b)) (ih { s with factor := b :: s.factor })

private theorem sum_bit (s : Tapes) (b : Bool) :
    step (ready .reverseSum { s with reversedSum := b :: s.reversedSum }) =
      some (ready .reverseSum { s with accumulator := b :: s.accumulator }) := by side_step

private theorem sum_end (s : Tapes) :
    step (ready .reverseSum { s with reversedSum := [] }) =
      some (ready .digit { s with reversedSum := [] }) := by side_step

private theorem reverse_sum (word : List Bool) (s : Tapes) :
    RunsIn (ready .reverseSum { s with reversedSum := word }) (ready .digit
      { s with reversedSum := [], accumulator := word.reverse ++ s.accumulator }) (word.length + 1) := by
  induction word generalizing s with
  | nil => exact one (sum_end s)
  | cons b word ih =>
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (word.length + 1)] using!
      thenRun (one (sum_bit { s with reversedSum := word } b)) (ih { s with accumulator := b :: s.accumulator })

private theorem digit_one (s : Tapes) :
    step (ready .digit { s with multiplier := true :: s.multiplier }) =
      some (addition false s.factor s.accumulator s) := by unfold addition; side_step

private theorem digit_zero (s : Tapes) :
    step (ready .digit { s with multiplier := false :: s.multiplier }) =
      some (ready .digit { s with factor := false :: s.factor }) := by side_step

private theorem digit_end (s : Tapes) :
    step (ready .digit { s with multiplier := [] }) =
      some (ready .reverseThreshold { s with multiplier := [], accumulator := false :: s.accumulator }) := by side_step

private def multiplying (a b digits : List Bool) (s : Tapes) : Cfg :=
  ready .digit { s with factor := a, accumulator := b, multiplier := digits, savedFactor := [], reversedSum := [] }

private theorem multiply_digit (a b digits : List Bool) (bit : Bool) (s : Tapes) :
    RunsIn (multiplying a b (bit :: digits) s)
      (multiplying (false :: a) (if bit then add a b else b) digits s) (3 * max a.length b.length + 5) := by
  cases bit with
  | false =>
    exact widen (one (digit_zero { s with
      factor := a, accumulator := b, multiplier := digits, savedFactor := [], reversedSum := [] })) (by omega)
  | true =>
    let frame := { s with factor := a, accumulator := b, multiplier := digits, savedFactor := [], reversedSum := [] }
    have first := one (digit_one frame)
    have second := add_pass a b false frame rfl
    have third := restore_factor a.reverse { frame with accumulator := [], factor := [], reversedSum := (add a b).reverse }
    have fourth := reverse_sum (add a b).reverse { frame with factor := false :: a, accumulator := [], savedFactor := [] }
    dsimp only [frame] at first second third fourth
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at second third fourth
    have all := thenRun first (thenRun second (thenRun third fourth))
    have len := add_length a b
    exact widen all (by omega)

private theorem multiply_run (a b digits : List Bool) (s : Tapes) (cap : Nat)
    (ha : a.length ≤ cap) (hb : b.length ≤ cap) :
    RunsIn (multiplying a b digits s) (ready .reverseThreshold { s with
      factor := List.replicate digits.length false ++ a, accumulator := false :: accumulate a b digits,
      multiplier := [], savedFactor := [], reversedSum := [] })
      (digits.length * (3 * (cap + digits.length) + 5) + 1) := by
  induction digits generalizing a b cap with
  | nil =>
    simpa only [List.length_nil, List.replicate_zero, List.nil_append, accumulate, Nat.zero_mul, Nat.zero_add] using!
      one (digit_end { s with factor := a, accumulator := b, savedFactor := [], reversedSum := [] })
  | cons bit digits ih =>
    have first := multiply_digit a b digits bit s
    have len : (if bit then add a b else b).length ≤ cap + 1 := by
      cases bit
      · simpa using (show b.length ≤ cap + 1 by omega)
      · simpa using (add_length a b).trans (show max a.length b.length + 1 ≤ cap + 1 by omega)
    have rest := ih (false :: a) (if bit then add a b else b) (cap + 1) (by simpa using ha) len
    have all := thenRun first rest
    have hshift : List.replicate digits.length false ++ false :: a = List.replicate (digits.length + 1) false ++ a := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    simp only [hshift] at all
    change RunsIn _ _ ((digits.length + 1) * (3 * (cap + (digits.length + 1)) + 5) + 1)
    refine widen all ?_
    rw [Nat.add_mul digits.length 1, Nat.one_mul, show cap + 1 + digits.length = cap + (digits.length + 1) by omega]
    omega

private theorem threshold_bit (s : Tapes) (b : Bool) :
    step (ready .reverseThreshold { s with accumulator := b :: s.accumulator }) =
      some (ready .reverseThreshold { s with threshold := b :: s.threshold }) := by side_step

private theorem threshold_end (s : Tapes) :
    step (ready .reverseThreshold { s with accumulator := [] }) =
      some (ready .trimThreshold { s with accumulator := [] }) := by side_step

private theorem reverse_threshold (word : List Bool) (s : Tapes) :
    RunsIn (ready .reverseThreshold { s with accumulator := word })
      (ready .trimThreshold { s with accumulator := [], threshold := word.reverse ++ s.threshold }) (word.length + 1) := by
  induction word generalizing s with
  | nil => exact one (threshold_end s)
  | cons b word ih =>
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (word.length + 1)] using!
      thenRun (one (threshold_bit { s with accumulator := word } b)) (ih { s with threshold := b :: s.threshold })

private theorem trim_zero (s : Tapes) :
    step (ready .trimThreshold { s with threshold := false :: s.threshold }) =
      some (ready .trimThreshold s) := by side_step

private theorem trim_end (s : Tapes) (h : s.threshold = [] ∨ ∃ rest, s.threshold = true :: rest) :
    step (ready .trimThreshold s) = some (ready .borrow s) := by
  obtain ⟨raw, side, width, p, pred, a, b, acc, hold, sum, t⟩ := s
  rcases h with h | ⟨rest, h⟩ <;> cases h <;> side_step

private theorem trim_run (word : List Bool) (s : Tapes) :
    RunsIn (ready .trimThreshold { s with threshold := word }) (ready .borrow { s with threshold := trim word })
      (word.length + 1) := by
  induction word with
  | nil => exact one (trim_end { s with threshold := [] } (Or.inl rfl))
  | cons b word ih =>
    cases b with
    | false =>
      simpa only [trim, List.length_cons, Nat.add_comm 1 (word.length + 1)] using!
        thenRun (one (trim_zero { s with threshold := word })) ih
    | true => exact widen (one (trim_end { s with threshold := true :: word } (Or.inr ⟨word, rfl⟩))) (by simp)

private theorem borrow_zero (s : Tapes) :
    step (ready .borrow { s with predecessorInput := false :: s.predecessorInput }) =
      some (ready .borrow { s with predecessor := true :: s.predecessor }) := by side_step

private theorem borrow_one (s : Tapes) :
    step (ready .borrow { s with predecessorInput := true :: s.predecessorInput }) =
      some (ready .copyPredecessor { s with predecessor := false :: s.predecessor }) := by side_step

private theorem borrow_end (s : Tapes) :
    step (ready .borrow { s with predecessorInput := [] }) =
      some (config none clear { s with predecessorInput := [] }) := by side_step

private theorem predecessor_bit (s : Tapes) (b : Bool) :
    step (ready .copyPredecessor { s with predecessorInput := b :: s.predecessorInput }) =
      some (ready .copyPredecessor { s with predecessor := b :: s.predecessor }) := by side_step

private theorem predecessor_end (s : Tapes) :
    step (ready .copyPredecessor { s with predecessorInput := [] }) =
      some (config none clear { s with predecessorInput := [] }) := by side_step

private theorem copy_predecessor (word : List Bool) (s : Tapes) :
    RunsIn (ready .copyPredecessor { s with predecessorInput := word })
      (config none clear { s with predecessorInput := [], predecessor := word.reverse ++ s.predecessor }) (word.length + 1) := by
  induction word generalizing s with
  | nil => exact one (predecessor_end s)
  | cons b word ih =>
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (word.length + 1)] using!
      thenRun (one (predecessor_bit { s with predecessorInput := word } b)) (ih { s with predecessor := b :: s.predecessor })

private theorem borrow_run (word out : List Bool) (s : Tapes) (h : decrement word = some out) :
    RunsIn (ready .borrow { s with predecessorInput := word })
      (config none clear { s with predecessorInput := [], predecessor := out.reverse ++ s.predecessor }) (word.length + 1) := by
  induction word generalizing out s with
  | nil => cases h
  | cons b word ih =>
    cases b with
    | true =>
      cases h
      simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
        Nat.add_comm 1 (word.length + 1)] using!
        thenRun (one (borrow_one { s with predecessorInput := word }))
          (copy_predecessor word { s with predecessor := false :: s.predecessor })
    | false =>
      cases p : decrement word with
      | none => simp [decrement, p] at h
      | some tail =>
        simp only [decrement, p, Option.map_some, Option.some.injEq] at h
        subst out
        simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
          Nat.add_comm 1 (word.length + 1)] using!
          thenRun (one (borrow_zero { s with predecessorInput := word })) (ih tail { s with predecessor := true :: s.predecessor } p)

theorem predecessorWord_spec (bits : List Bool) :
    ThresholdEncoding.readNat (predecessorWord bits) = ThresholdEncoding.readNat bits - 1 ∧
      (predecessorWord bits).length = (ThresholdEncoding.readNat bits).size := by
  let n := ThresholdEncoding.readNat bits
  let side := (ThresholdEncoding.encodeNat n).reverse
  have value : littleValue side = n := by rw [← readNat_little, ThresholdEncoding.readNat_encode]
  unfold predecessorWord
  change ThresholdEncoding.readNat ((decrement side).getD []).reverse = n - 1 ∧
    ((decrement side).getD []).reverse.length = n.size
  cases h : decrement side with
  | none =>
    have zero := (decrement_none side).mp h
    rw [value] at zero
    simp [zero, readNat_little, littleValue]
  | some out =>
    obtain ⟨length, v⟩ := decrement_some h
    rw [value] at v
    simp only [Option.getD_some, readNat_little, List.reverse_reverse, List.length_reverse]
    exact ⟨by omega, by rw [length]; simp [side]⟩

private theorem run_predecessor (bits : List Bool) (s : Tapes) :
    let side := (ThresholdEncoding.encodeNat (ThresholdEncoding.readNat bits)).reverse
    RunsIn (ready .borrow { s with predecessorInput := side, predecessor := [] })
      (config none clear { s with predecessorInput := [], predecessor := predecessorWord bits }) (side.length + 1) := by
  dsimp only
  let n := ThresholdEncoding.readNat bits
  let side := (ThresholdEncoding.encodeNat n).reverse
  change RunsIn (ready .borrow { s with predecessorInput := side, predecessor := [] }) _ (side.length + 1)
  cases h : decrement side with
  | none =>
    have value : littleValue side = n := by rw [← readNat_little, ThresholdEncoding.readNat_encode]
    have zero := (decrement_none side).mp h
    rw [value] at zero
    have empty : side = [] := by simp [side, zero]; rfl
    have result : predecessorWord bits = [] := by
      unfold predecessorWord
      change ((decrement side).getD []).reverse = []
      rw [h]
      rfl
    rw [empty, result]
    exact one (borrow_end { s with predecessor := [] })
  | some out =>
    have result : predecessorWord bits = out.reverse := by
      unfold predecessorWord
      change ((decrement side).getD []).reverse = out.reverse
      rw [h]
      rfl
    rw [result]
    simpa only [List.append_nil] using! borrow_run side out { s with predecessor := [] } h

private theorem initial (bits : List Bool) : initList machine bits = ready .stripSide { raw := bits } := by
  unfold initList ready config
  congr 1
  funext k
  cases k <;> rfl

/-- The compiler's arithmetic uses only tapes of linear length. It leaves
the canonical side bits in little-endian order, the same-width predecessor
in big-endian order, and the canonical binary rank threshold. -/
theorem run_arithmetic (bits : List Bool) :
    Nonempty (EvalsToInTime machine.step (initList machine bits) (some (final bits)) (timeBound bits.length)) ∧
      machine.step (final bits) = none := by
  let n := ThresholdEncoding.readNat bits
  let side := (ThresholdEncoding.encodeNat n).reverse
  let w := side.length
  let input := copies side {}
  let stage : Tapes := {
    side, width := List.replicate w true, predecessorInput := side, factor := List.replicate w false ++ side }
  let product := false :: accumulate side [] side
  have value : littleValue side = n := by rw [← readNat_little, ThresholdEncoding.readNat_encode]
  have threshold : trim product.reverse = ThresholdEncoding.encodeNat (2 * (n * n)) := by
    rw [trim_eq_encode, readNat_little, List.reverse_reverse]
    simp [product, littleValue, accumulate_value, value]
  have width : w ≤ bits.length := by
    have len := trim_length bits
    rw [trim_eq_encode] at len
    simpa only [w, side, n, List.length_reverse] using len
  have productLength : product.length ≤ 2 * w + 1 := by
    have len := accumulate_length side [] side
    simp only [List.length_nil, Nat.max_zero] at len
    simp only [product, w, List.length_cons]
    omega
  have load := copy_raw bits
  rw [trim_eq_encode] at load
  have entry : ready .digit input = multiplying side [] side input := by
    simp [input, copies, multiplying]
  change RunsIn (ready .stripSide { raw := bits }) (ready .digit input) _ at load
  rw [entry] at load
  have multiply : RunsIn (multiplying side [] side input) (ready .reverseThreshold { stage with accumulator := product })
      (w * (3 * (w + w) + 5) + 1) := by
    simpa only [stage, input, copies, List.append_nil, w, product] using!
      multiply_run side [] side input w le_rfl (Nat.zero_le _)
  have reverse : RunsIn (ready .reverseThreshold { stage with accumulator := product })
      (ready .trimThreshold { stage with threshold := product.reverse }) (product.length + 1) := by
    simpa only [stage, List.append_nil] using! reverse_threshold product stage
  have trimmed := trim_run product.reverse stage
  rw [threshold, List.length_reverse] at trimmed
  have prepare := run_predecessor bits { stage with threshold := ThresholdEncoding.encodeNat (2 * (n * n)) }
  have finish : RunsIn (ready .borrow { stage with threshold := ThresholdEncoding.encodeNat (2 * (n * n)) })
      (final bits) (w + 1) := by
    simpa only [final, stage, w, side, n, List.length_reverse, ThresholdEncoding.encodeNat_length] using! prepare
  have total := thenRun load (thenRun multiply (thenRun reverse (thenRun trimmed finish)))
  constructor
  · rw [initial]
    refine widen total ?_
    have clock : w * (3 * (w + w) + 5) ≤ bits.length * (3 * (bits.length + bits.length) + 5) :=
      Nat.mul_le_mul width (by omega)
    change bits.length + 1 + (w * (3 * (w + w) + 5) + 1 +
      (product.length + 1 + (product.length + 1 + (w + 1)))) ≤ timeBound bits.length
    unfold timeBound
    rw [Nat.mul_add bits.length, show bits.length * (3 * (bits.length + bits.length)) = 6 * bits.length ^ 2 by ring] at clock
    nlinarith only [clock, width, productLength, Nat.zero_le (bits.length ^ 2)]
  · rfl

end NPOracle.GridTiling.TilingSideTM
