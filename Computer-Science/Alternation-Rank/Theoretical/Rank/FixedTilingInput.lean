import Theoretical.Rank.FixedTilingInputModel
import Theoretical.Tiling.TilingInput
import Theoretical.Machines.Core.BinaryWord

namespace NPOracle.GridTiling.FixedTilingInput

open ThresholdEncoding Turing StateTransition

theorem wrap_length (rules : TilingInput) (bits : List Bool) :
    (wrap rules bits).length ≤ bits.length + (header rules).length := by
  unfold wrap
  split <;> simp [Nat.add_comm]

theorem read_with_rules (rules : TilingInput) (bits : List Bool) :
    readTilingInput (header rules ++ bits) = some { rules with side := readNat bits } := by
  let rows := encodeTable rules.horizontal ++ (encodeTable rules.vertical ++ bits)
  have room : rules.corner.val < rules.tiles ∧ 2 * (rules.tiles * rules.tiles) ≤ rows.length :=
    ⟨rules.corner.isLt, by simp [rows, Nat.two_mul]⟩
  have hh : readTable rows = rules.horizontal := by
    funext i j
    exact readTable_encode rules.horizontal i j _
  have hv : readTable (rows.drop (rules.tiles * rules.tiles)) = rules.vertical := by
    unfold rows
    rw [List.drop_left' (encodeTable_length rules.horizontal)]
    funext i j
    exact readTable_encode rules.vertical i j _
  have hs : rows.drop (2 * (rules.tiles * rules.tiles)) = bits := by
    unfold rows
    rw [← List.append_assoc, List.drop_left' (by simp [Nat.two_mul] :
      (encodeTable rules.horizontal ++ encodeTable rules.vertical).length = 2 * (rules.tiles * rules.tiles))]
  simp only [header, readTilingInput, List.append_assoc, readUnary_encode, bind, Option.bind_some]
  change (if h : rules.corner.val < rules.tiles ∧ 2 * (rules.tiles * rules.tiles) ≤ rows.length then some _ else none) = _
  rw [dite_eq_left room, hh, hv, hs]

private theorem little_eq_zero (bits : List Bool) : BinaryWord.littleValue bits = 0 ↔ bits.any id = false := by
  induction bits with
  | nil => simp [BinaryWord.littleValue]
  | cons b bits ih =>
    cases b <;> simp [BinaryWord.littleValue, ih]

theorem positive_side (bits : List Bool) : 0 < readNat bits ↔ bits.any id = true := by
  rw [← Nat.ne_zero_iff_zero_lt, BinaryWord.readNat_little, ne_eq, little_eq_zero, List.any_reverse]
  cases bits.any id <;> decide

theorem wrap_language (rules : TilingInput) (bits : List Bool) :
    TilingLanguage (wrap rules bits) ↔
      0 < readNat bits ∧ FullTiling ({ rules with side := readNat bits } : TilingInput).grid := by
  unfold wrap TilingLanguage
  rw [positive_side]
  cases h : bits.any id with
  | false => simp [readTilingInput, readUnary, bind]
  | true => simp [read_with_rules]

theorem to_global_threshold (rules : TilingInput) (bits : List Bool) :
    GlobalRankEncoding.Language (reduceTilingGlobal (wrap rules bits)) ↔
      0 < readNat bits ∧ FullTiling ({ rules with side := readNat bits } : TilingInput).grid :=
  (reduceTilingGlobal_correct (wrap rules bits)).1.trans (wrap_language rules bits)

theorem to_actual_threshold (rules : TilingInput) (bits : List Bool) :
    ActualRankEncoding.Language (reduceTilingActual (wrap rules bits)) ↔
      0 < readNat bits ∧ FullTiling ({ rules with side := readNat bits } : TilingInput).grid :=
  (reduceTilingActual_correct (wrap rules bits)).1.trans (wrap_language rules bits)

private def tapes (input reversed output : List Bool) : ∀ k, List (Alphabet k)
  | .input => input
  | .reversed => reversed
  | .output => output

private def scan (input rev : List Bool) (seen : Bool) : Cfg :=
  ⟨some .scan, (none, seen), tapes input rev []⟩

private def restore (rev output : List Bool) : Cfg :=
  ⟨some .restore, (none, false), tapes [] rev output⟩

private def finish (rev output : List Bool) : Cfg :=
  ⟨none, (none, false), tapes [] rev output⟩

private abbrev RunsIn (rules : TilingInput) (a b : Cfg) (time : Nat) : Prop :=
  Nonempty (EvalsToInTime (machine rules).step a (some b) time)

private theorem one {rules : TilingInput} {a b : Cfg} (h : (machine rules).step a = some b) :
    RunsIn rules a b 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {rules : TilingInput} {a b c : Cfg} {p q : Nat}
    (h : RunsIn rules a b p) (k : RunsIn rules b c q) : RunsIn rules a c (p + q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine rules).step p q a b (some c) h k⟩

private theorem widen {rules : TilingInput} {a b : Cfg} {p q : Nat}
    (h : RunsIn rules a b p) (hp : p ≤ q) : RunsIn rules a b q := by
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans hp⟩⟩

local macro "tape_step" : tactic =>
  `(tactic| simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, scan, restore, finish, jump, tapes]
    <;> congr <;> funext k <;> cases k <;> rfl)

private theorem scan_step (rules : TilingInput) (b : Bool) (input rev : List Bool) (seen : Bool) :
    (machine rules).step (scan (b :: input) rev seen) = some (scan input (b :: rev) (seen || b)) := by
  tape_step

private theorem scan_end (rules : TilingInput) (rev : List Bool) (seen : Bool) :
    (machine rules).step (scan [] rev seen) = some (if seen then restore rev [] else finish rev []) := by
  cases seen <;> tape_step

private theorem scan_run (rules : TilingInput) (bits rev : List Bool) (seen : Bool) :
    RunsIn rules (scan bits rev seen) (if seen || bits.any id then restore (bits.reverse ++ rev) []
      else finish (bits.reverse ++ rev) []) (bits.length + 1) := by
  induction bits generalizing rev seen with
  | nil => simpa using one (scan_end rules rev seen)
  | cons b bits ih =>
    simpa only [List.any_cons, id_eq, Bool.or_assoc, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_left_comm 1 bits.length, Nat.add_assoc] using
      thenRun (one (scan_step rules b bits rev seen)) (ih (b :: rev) (seen || b))

private theorem restore_step (rules : TilingInput) (b : Bool) (rev out : List Bool) :
    (machine rules).step (restore (b :: rev) out) = some (restore rev (b :: out)) := by
  tape_step

private theorem emit_bits (bits out : List Bool) :
    TM2.stepAux (emit bits) (none, false) (tapes [] [] out) = finish [] (bits.reverse ++ out) := by
  induction bits generalizing out with
  | nil => rfl
  | cons b bits ih =>
    have h : Function.update (tapes [] [] out) .output (b :: out) = tapes [] [] (b :: out) := by
      funext k
      cases k <;> rfl
    change TM2.stepAux (emit bits) (none, false) (Function.update (tapes [] [] out) .output (b :: out)) = _
    rw [h, ih, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem restore_end (rules : TilingInput) (out : List Bool) :
    (machine rules).step (restore [] out) = some (finish [] (header rules ++ out)) := by
  have h : Function.update (tapes [] [] out) .reversed [] = tapes [] [] out := by
    funext k
    cases k <;> rfl
  change some (TM2.stepAux (emit (header rules).reverse) (none, false)
    (Function.update (tapes [] [] out) .reversed [])) = _
  rw [h, emit_bits, List.reverse_reverse]

private theorem restore_run (rules : TilingInput) (rev out : List Bool) :
    RunsIn rules (restore rev out) (finish [] (header rules ++ rev.reverse ++ out)) (rev.length + 1) := by
  induction rev generalizing out with
  | nil => simpa using one (restore_end rules out)
  | cons b rev ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_left_comm 1 rev.length, Nat.add_assoc] using
      thenRun (one (restore_step rules b rev out)) (ih (b :: out))

/-- The fixed table changes only the finite code that prepends the
header. The clock is linear in the length of the side word. -/
theorem wrap_machine (rules : TilingInput) (bits : List Bool) :
    ∃ c, Nonempty (EvalsToInTime (machine rules).step (initList (machine rules) bits) (some c) (2 * (bits.length + 1))) ∧
      (machine rules).step c = none ∧ c.stk .output = wrap rules bits := by
  have hstart : initList (machine rules) bits = scan bits [] false := by
    unfold initList scan
    congr 1
    funext k
    cases k <;> rfl
  rw [hstart]
  have hs := scan_run rules bits [] false
  simp only [Bool.false_or, List.append_nil] at hs
  cases h : bits.any id with
  | false =>
    simp only [h, Bool.false_eq_true, ite_false] at hs
    exact ⟨_, widen hs (by omega), rfl, by rw [wrap, h]; rfl⟩
  | true =>
    simp only [h, ite_true] at hs
    have restoreAll := restore_run rules bits.reverse []
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at restoreAll
    exact ⟨_, widen (thenRun hs restoreAll) (by omega), rfl, by rw [wrap, h]; rfl⟩

end NPOracle.GridTiling.FixedTilingInput
