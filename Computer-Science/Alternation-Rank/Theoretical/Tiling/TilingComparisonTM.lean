import Theoretical.Tiling.TilingComparisonTMModel
import Theoretical.Tiling.TilingFormulaEncoding

namespace NPOracle.GridTiling.TilingComparisonTM

open Turing StateTransition ThresholdEncoding FormulaWireBlockTM
open Lean.Parser.Tactic

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (x y : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step x (some y) n)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {x y z : Cfg} {a b : Nat} (h : RunsIn x y a) (k : RunsIn y z b) :
    RunsIn x z (a + b) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step a b x y (some z) h k⟩

private theorem widen {x y : Cfg} {a b : Nat} (h : RunsIn x y a) (hab : a ≤ b) : RunsIn x y b := by
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans hab⟩⟩

private def emitWord (word : List Bool) (s : Tapes) : Tapes :=
  { s with reversed := word.reverse ++ s.reversed }

private def addCount (k : Option CountStack) (n : Nat) (s : Tapes) : Tapes :=
  match k with
  | none => s
  | some k => s.withCount k (List.replicate n () ++ s.count k)

private def repeatWord (word : List Bool) (n : Nat) : List Bool :=
  (List.replicate n word).flatten

private theorem repeatWord_succ (word : List Bool) (n : Nat) :
    repeatWord word (n + 1) = repeatWord word n ++ word := by
  rw [repeatWord, List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

private theorem repeatWord_cons (word : List Bool) (n : Nat) :
    repeatWord word (n + 1) = word ++ repeatWord word n := by
  simp [repeatWord, List.replicate_succ]

@[simp] private theorem repeatWord_zero (word : List Bool) : repeatWord word 0 = [] := rfl

private theorem replicate_add_head {α : Type} (n : Nat) (b : α) (s : List α) :
    List.replicate n b ++ b :: s = List.replicate (n + 1) b ++ s := by
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

private def depositBits (pass : BitPass) (xs : List Bool) (s : Tapes) : Tapes :=
  emitWord (repeatWord pass.token xs.length)
    (addCount pass.counter xs.length (s.withBits pass.dst (xs.reverse ++ s.bits pass.dst)))

private def scannedBits (pass : BitPass) (xs : List Bool) (s : Tapes) : Tapes :=
  emitWord pass.stopBits ((depositBits pass xs s).withBits pass.src [])

private def depositCount (pass : CountPass) (n : Nat) (s : Tapes) : Tapes :=
  emitWord (repeatWord pass.token n) (addCount pass.extra n (addCount pass.dst n s))

private def scannedCount (pass : CountPass) (n : Nat) (s : Tapes) : Tapes :=
  emitWord pass.stopBits ((depositCount pass n s).withCount pass.src [])

local macro "machine_step" : tactic =>
  `(tactic| simp [step, ready, config, instructions, readBit, saveBit, jump, finish, tick, emit,
    depositBits, scannedBits, depositCount, scannedCount, repeatWord, emitWord, addCount,
    Tapes.withBits, Tapes.withCount, BitPass.src, BitPass.dst, BitPass.counter, BitPass.token, BitPass.stopBits,
    BitPass.next, CountPass.src, CountPass.dst, CountPass.token, CountPass.extra, CountPass.stopBits,
    CountPass.next, orHeader, andHeader, pairHeader, negativeWireTag, positiveWireTag, trueBits, falseBits,
    unary, List.replicate_succ, TM2.step, TM2.stepAux, Function.update] <;> congr <;> funext k <;>
    cases k with | bits k | count k => cases k <;> rfl | _ => rfl)

private theorem bit_step (pass : BitPass) (b : Bool) (xs : List Bool) (s : Tapes) :
    step (ready (.scanBits pass) (s.withBits pass.src (b :: xs))) =
      some (ready (.scanBits pass) ((depositBits pass [b] s).withBits pass.src xs)) := by
  cases pass <;> machine_step

private theorem bit_stop (pass : BitPass) (s : Tapes) :
    step (ready (.scanBits pass) (s.withBits pass.src [])) =
      some (ready pass.next (scannedBits pass [] s)) := by
  cases pass <;> machine_step

private theorem count_step (pass : CountPass) (n : Nat) (s : Tapes) :
    step (ready (.scanCount pass) (s.withCount pass.src (List.replicate (n + 1) ()))) =
      some (ready (.scanCount pass) ((depositCount pass 1 s).withCount pass.src (List.replicate n ()))) := by
  cases pass <;> simp only [List.replicate_succ] <;> machine_step

private theorem count_stop (pass : CountPass) (s : Tapes) :
    step (ready (.scanCount pass) (s.withCount pass.src [])) =
      some (ready pass.next (scannedCount pass 0 s)) := by
  cases pass <;> machine_step

private theorem deposit_bits_cons (pass : BitPass) (b : Bool) (xs : List Bool) (s : Tapes) :
    depositBits pass xs (depositBits pass [b] s) = depositBits pass (b :: xs) s := by
  cases pass <;> simp [depositBits, addCount, emitWord, Tapes.withBits, Tapes.withCount, BitPass.dst,
    BitPass.counter, List.reverse_cons, List.reverse_append, List.append_assoc, repeatWord_cons, replicate_add_head]

private theorem deposit_count_succ (pass : CountPass) (n : Nat) (s : Tapes) :
    depositCount pass n (depositCount pass 1 s) = depositCount pass (n + 1) s := by
  cases pass <;> simp [depositCount, addCount, emitWord, Tapes.withCount, CountPass.dst, CountPass.extra,
    repeatWord_cons, List.reverse_append, List.append_assoc, replicate_add_head]
  all_goals funext k; cases k <;> simp [Function.update]

private theorem scan_bits (pass : BitPass) (xs : List Bool) (s : Tapes) :
    RunsIn (ready (.scanBits pass) (s.withBits pass.src xs)) (ready pass.next (scannedBits pass xs s))
      (xs.length + 1) := by
  induction xs generalizing s with
  | nil => exact one (bit_stop pass s)
  | cons b xs ih =>
    have run := thenRun (one (bit_step pass b xs s)) (ih (depositBits pass [b] s))
    simpa only [scannedBits, deposit_bits_cons, List.length_cons, Nat.add_comm 1 (xs.length + 1)] using run

private theorem scan_count (pass : CountPass) (n : Nat) (s : Tapes) :
    RunsIn (ready (.scanCount pass) (s.withCount pass.src (List.replicate n ())))
      (ready pass.next (scannedCount pass n s)) (n + 1) := by
  induction n generalizing s with
  | zero => exact one (count_stop pass s)
  | succ n ih =>
    have run := thenRun (one (count_step pass n s)) (ih (depositCount pass 1 s))
    simpa only [scannedCount, deposit_count_succ, Nat.add_comm 1 (n + 1)] using run

private theorem bitsRun (p : BitPass) (s : Tapes) :
    RunsIn (ready (.scanBits p) s) (ready p.next (scannedBits p (s.bits p.src) s))
      ((s.bits p.src).length + 1) := by
  simpa [Tapes.withBits] using scan_bits p (s.bits p.src) s

private theorem countRun (p : CountPass) (s : Tapes) :
    RunsIn (ready (.scanCount p) s) (ready p.next (scannedCount p (s.count p.src).length s))
      ((s.count p.src).length + 1) := by
  have same (xs : List Unit) : List.replicate xs.length () = xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih => cases a; simp [List.replicate_succ, ih]
  simpa [same, Tapes.withCount] using scan_count p (s.count p.src).length s

private def frame (base pivot width wire : Nat) (raw saved scratch rev : List Bool) : Tapes :=
  { bits := fun k => match k with | .raw => raw | .saved => saved | .scratch => scratch
    count := fun k => List.replicate (match k with
      | .base => base | .pivot => pivot | .width => width | .wire => wire | .scratch => 0) ()
    reversed := rev }

private theorem frame_bits (base pivot width wire : Nat) (raw saved scratch rev : List Bool) :
    (frame base pivot width wire raw saved scratch rev).bits .raw = raw ∧
    (frame base pivot width wire raw saved scratch rev).bits .saved = saved ∧
    (frame base pivot width wire raw saved scratch rev).bits .scratch = scratch := by
  exact ⟨rfl, rfl, rfl⟩

private theorem repeat_one (n : Nat) : repeatWord [true] n = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatWord_cons, List.replicate_succ, ih]

private theorem repeat_empty (n : Nat) : repeatWord [] n = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatWord_cons, ih]

private theorem deposit_add_empty (n : Nat) (s : List Unit) :
    List.replicate n () ++ (List.replicate s.length ()) = List.replicate (n + s.length) () := by
  rw [List.replicate_add]

private theorem unaryRev (n : Nat) : (unary n).reverse = false :: List.replicate n true := by
  simp [unary, List.reverse_append]

private theorem revAppend (s t v : List Bool) :
    t.reverse ++ (s.reverse ++ v) = (s ++ t).reverse ++ v := by simp [List.reverse_append, List.append_assoc]

local macro "frames" : tactic =>
  `(tactic| simp [frame, ready, config, Tapes.withBits, Tapes.withCount, Function.update])

local macro "scans" h:location : tactic =>
  `(tactic| simp [scannedBits, depositBits, scannedCount, depositCount, addCount, emitWord,
    BitPass.src, BitPass.dst, BitPass.counter, BitPass.token, BitPass.stopBits, BitPass.next,
    CountPass.src, CountPass.dst, CountPass.extra, CountPass.token, CountPass.stopBits, CountPass.next,
    frame, Tapes.withBits, Tapes.withCount, Function.update, List.length_replicate, List.replicate_zero,
    List.nil_append, List.append_nil, List.reverse_nil, List.reverse_reverse, List.length_reverse,
    repeatWord_zero, repeat_empty, repeat_one] $h)

local macro "same_frame" : tactic =>
  `(tactic| first
    | rfl
    | omega
    | (simp [frame, unaryRev, andHeader, List.append_assoc]; first
        | constructor <;> funext k <;> cases k <;> rfl
        | funext k <;> cases k <;> rfl))

private theorem base_init (base : Nat) (raw rev : List Bool) :
    RunsIn (ready (.scanCount .baseInit) (frame base 0 0 0 raw [] [] rev))
      (ready (.scanBits .header) (frame base base 0 0 raw [] [] rev)) (2 * (base + 1)) := by
  let s := frame base 0 0 0 raw [] [] rev
  let t := scannedCount .baseInit base s
  have a := countRun .baseInit s
  have b := countRun .restoreBaseInit t
  dsimp only [t, s] at a b
  scans at a b
  have h := thenRun a b
  convert h using 2 <;> same_frame

private theorem disjunction_header (base : Nat) (raw rev : List Bool) :
    RunsIn (ready (.scanBits .header) (frame base base 0 0 raw [] [] rev))
      (ready .pivot (frame base base raw.length 0 raw [] [] ((unary raw.length).reverse ++ rev)))
      (2 * (raw.length + 1)) := by
  let s := frame base base 0 0 raw [] [] rev
  let t := scannedBits .header raw s
  have a := bitsRun .header s
  have b := bitsRun .restoreHeader t
  dsimp only [t, s] at a b
  scans at a b
  have h := thenRun a b
  convert h using 2 <;> same_frame

private theorem count_pivot (base pivot width : Nat) (raw saved rev : List Bool) :
    RunsIn (ready (.scanCount .pivot) (frame base pivot width 0 raw saved [] rev))
      (ready (.scanCount .width)
        (frame base pivot width 0 raw saved [] ((unary pivot ++ andHeader).reverse ++ rev)))
      (2 * (pivot + 1)) := by
  let s := frame base pivot width 0 raw saved [] rev
  have a := countRun .pivot s
  have b := countRun .restorePivot (scannedCount .pivot pivot s)
  dsimp only [s] at a b
  scans at a b
  have h := thenRun a b
  convert h using 2 <;> same_frame

private theorem count_width (base pivot width : Nat) (raw saved rev : List Bool) :
    RunsIn (ready (.scanCount .width) (frame base pivot width 0 raw saved [] rev))
      (ready (.scanBits .prefix) (frame base pivot width 0 raw saved [] ((unary width).reverse ++ rev)))
      (2 * (width + 1)) := by
  let s := frame base pivot width 0 raw saved [] rev
  have a := countRun .width s
  have b := countRun .restoreWidth (scannedCount .width width s)
  dsimp only [s] at a b
  scans at a b
  have h := thenRun a b
  convert h using 2 <;> same_frame

private theorem prepare_arguments (base pivot width : Nat) (raw before rev : List Bool) :
    RunsIn (ready (.scanBits .prefix) (frame base pivot width 0 raw before.reverse [] rev))
      (ready .prefix (frame base pivot width base raw [] before rev))
      (before.length + 1 + 2 * (base + 1)) := by
  let s := frame base pivot width 0 raw before.reverse [] rev
  let t := scannedBits .prefix before.reverse s
  have a := bitsRun .prefix s
  have b := countRun .baseTerm t
  have c := countRun .restoreBaseTerm (scannedCount .baseTerm base t)
  dsimp only [s, t] at a b c
  scans at a b c
  have h := thenRun a (thenRun b c)
  convert h using 2 <;> same_frame

private theorem count_wire (base pivot width wire : Nat) (raw saved scratch rev : List Bool) :
    RunsIn (ready (.scanCount .wire) (frame base pivot width wire raw saved scratch rev))
      (ready .nextPrefix (frame base pivot width wire raw saved scratch ((unary wire).reverse ++ rev)))
      (2 * (wire + 1)) := by
  let s := frame base pivot width wire raw saved scratch rev
  have a := countRun .wire s
  have b := countRun .restoreWire (scannedCount .wire wire s)
  dsimp only [s] at a b
  scans at a b
  have h := thenRun a b
  convert h using 2 <;> same_frame

private def wireTag (b : Bool) := if b then positiveWireTag else negativeWireTag

private theorem prefix_step (base pivot width wire : Nat) (raw saved scratch rev : List Bool) (b : Bool) :
    step (ready .prefix (frame base pivot width wire raw saved (b :: scratch) rev)) =
      some (ready (.scanCount .wire)
        (frame base pivot width wire raw (b :: saved) scratch ((wireTag b).reverse ++ rev))) := by
  cases b <;> simp only [wireTag, Bool.false_eq_true, ite_false, ite_true] <;>
    unfold frame <;> machine_step

private theorem advance_prefix (base pivot width wire : Nat) (raw saved scratch rev : List Bool) :
    step (ready .nextPrefix (frame base pivot width wire raw saved scratch rev)) =
      some (ready .prefix (frame base pivot width (wire + 1) raw saved scratch rev)) := by
  unfold frame
  machine_step

private theorem wire_tag (wire : Nat) (b : Bool) : wireTag b ++ unary wire = atomBits wire (some b) := by
  cases b <;> rfl

private theorem prefixes (base pivot width wire : Nat) (raw saved scratch rev : List Bool) :
    RunsIn (ready .prefix (frame base pivot width wire raw saved scratch rev))
      (ready .prefix (frame base pivot width (wire + scratch.length) raw (scratch.reverse ++ saved) []
        ((arguments wire (scratch.map some)).reverse ++ rev)))
      (scratch.length * (2 * (wire + scratch.length) + 4)) := by
  induction scratch generalizing wire saved rev with
  | nil =>
    simpa [arguments] using (show RunsIn
      (ready .prefix (frame base pivot width wire raw saved [] rev))
      (ready .prefix (frame base pivot width wire raw saved [] rev)) 0 from ⟨EvalsToInTime.refl _ _⟩)
  | cons b scratch ih =>
    let r₁ := (wireTag b).reverse ++ rev
    let r₂ := (unary wire).reverse ++ r₁
    have a := one (prefix_step base pivot width wire raw saved scratch rev b)
    have w := count_wire base pivot width wire raw (b :: saved) scratch r₁
    have e := one (advance_prefix base pivot width wire raw (b :: saved) scratch r₂)
    have t := ih (wire + 1) (b :: saved) r₂
    have h := thenRun a (thenRun w (thenRun e t))
    refine widen (a := 1 + (2 * (wire + 1) + (1 + scratch.length * (2 * (wire + 1 + scratch.length) + 4)))) ?_ ?_
    · dsimp only [r₂, r₁] at h
      have he : wire + 1 + scratch.length = wire + (scratch.length + 1) := by omega
      simpa only [List.length_cons, List.reverse_cons, List.map_cons, List.append_assoc,
        List.singleton_append, arguments, revAppend, wire_tag, he] using h
    · simp only [List.length_cons]
      nlinarith only [Nat.zero_le scratch.length, Nat.zero_le wire]

private theorem tail_bits (base pivot width wire : Nat) (raw saved rev : List Bool) :
    RunsIn (ready .prefix (frame base pivot width wire raw saved [] rev))
      (ready .finishTerm
        (frame base pivot width 0 raw saved [] ((repeatWord trueBits (raw.length + 1)).reverse ++ rev)))
      (1 + (2 * (raw.length + 1) + (wire + 1))) := by
  let s := frame base pivot width wire raw saved [] (trueBits.reverse ++ rev)
  let t := scannedBits .tail raw s
  let u := scannedBits .restoreTail raw.reverse t
  have start :
      step (ready .prefix (frame base pivot width wire raw saved [] rev)) =
        some (ready (.scanBits .tail) s) := by unfold frame s; machine_step
  have a := bitsRun .tail s
  have b := bitsRun .restoreTail t
  have c := countRun .clearWire u
  dsimp only [s, t, u] at a b c
  scans at a b c
  have h := thenRun (one start) (thenRun a (thenRun b c))
  rw [repeatWord_cons, List.reverse_append, List.append_assoc]
  convert h using 2 <;> same_frame

private theorem arguments_append (base : Nat) (a b : List Mask) :
    arguments base (a ++ b) = arguments base a ++ arguments (base + a.length) b := by
  induction a generalizing base with
  | nil => simp [arguments]
  | cons x a ih =>
    simp only [List.cons_append, arguments, ih, List.length_cons, List.append_assoc]
    have index : base + 1 + a.length = base + (a.length + 1) := by omega
    rw [index]

private theorem constant_args (base n : Nat) :
    arguments base (List.replicate n none) = repeatWord trueBits n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, arguments, repeatWord_cons, ih, atomBits, trueBits]

private theorem advance_term (base pivot width : Nat) (raw saved rev : List Bool) :
    step (ready .finishTerm (frame base pivot width 0 raw saved [] rev)) =
      some (ready .pivot (frame base (pivot + 1) width 0 raw (true :: saved) [] rev)) := by
  unfold frame
  machine_step

private theorem pivot_true (base width : Nat) (before after rev : List Bool) :
    step (ready .pivot (frame base (base + before.length) width 0 (true :: after) before.reverse [] rev)) =
      some (ready (.scanCount .pivot)
        (frame base (base + before.length) width 0 after before.reverse []
          ((pairHeader ++ negativeWireTag).reverse ++ rev))) := by
  unfold frame
  machine_step

private def termClock (base width : Nat) : Nat := 25 * (width + 1) * (base + width + 1)

private theorem run_term (base width : Nat) (before after rev : List Bool) (b : Bool)
    (hwidth : before.length + (b :: after).length = width) :
    RunsIn (ready .pivot (frame base (base + before.length) width 0 (b :: after) before.reverse [] rev))
      (ready .pivot (frame base (base + (before ++ [b]).length) width 0 after
        (before ++ [b]).reverse [] ((term base before b after).reverse ++ rev)))
      (termClock base width) := by
  cases b with
  | false =>
    have pos : 0 < termClock base width := by unfold termClock; positivity
    refine widen (one ?_) pos
    simp only [term, Bool.false_eq_true, ite_false, List.length_append, List.length_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append, ← Nat.add_assoc]
    unfold frame
    machine_step
  | true =>
    let pivot := base + before.length
    let r₁ := (pairHeader ++ negativeWireTag).reverse ++ rev
    let r₂ := (unary pivot ++ andHeader).reverse ++ r₁
    let r₃ := (unary width).reverse ++ r₂
    let r₄ := (arguments base (before.map some)).reverse ++ r₃
    let r₅ := (repeatWord trueBits (after.length + 1)).reverse ++ r₄
    have a := one (pivot_true base width before after rev)
    have h₁ := count_pivot base pivot width after before.reverse r₁
    have h₂ := count_width base pivot width after before.reverse r₂
    have h₃ := prepare_arguments base pivot width after before r₃
    have h₄ := prefixes base pivot width base after [] before r₃
    have h₅ := tail_bits base pivot width pivot after before.reverse r₄
    have h₆ := one (advance_term base pivot width after before.reverse r₅)
    rw [List.append_nil] at h₄
    have run := thenRun a (thenRun h₁ (thenRun h₂ (thenRun h₃ (thenRun h₄ (thenRun h₅ h₆)))))
    have hw : (mask before after).length = width := by
      simpa only [mask, List.length_append, List.length_map, List.length_replicate, List.length_cons] using hwidth
    unfold mask at hw
    have hword : term base before true after = pairHeader ++ negativeWireTag ++ unary pivot ++
        andHeader ++ unary width ++ arguments base (before.map some) ++ repeatWord trueBits (after.length + 1) := by
      simp only [term, ite_true, formulaBits, hw, mask, arguments_append, constant_args, atomBits,
        negativeWireTag, andHeader, pivot, List.append_assoc]
    have hout : r₅ = (term base before true after).reverse ++ rev := by
      simp only [r₅, r₄, r₃, r₂, r₁, hword, List.reverse_append, List.append_assoc]
    unfold termClock
    refine widen (a := 1 + (2 * (pivot + 1) + (2 * (width + 1) +
      (before.length + 1 + 2 * (base + 1) + (before.length * (2 * pivot + 4) +
        (1 + (2 * (after.length + 1) + (pivot + 1)) + 1)))))) ?_ ?_
    · simpa only [hout, List.length_append, List.length_singleton, List.reverse_append,
        List.reverse_singleton, List.singleton_append, ← Nat.add_assoc, pivot] using run
    · have hb : before.length ≤ width := by simp only [List.length_cons] at hwidth; omega
      have ha : after.length ≤ width := by simp only [List.length_cons] at hwidth; omega
      have hp : pivot ≤ base + width := Nat.add_le_add_left hb _
      have hk := Nat.mul_le_mul hb (show 2 * pivot + 4 ≤ 2 * (base + width) + 4 by omega)
      nlinarith only [hk, hb, ha, hp, Nat.zero_le (base * width), Nat.zero_le (width * width)]

private theorem run_terms (base width : Nat) (before raw rev : List Bool)
    (hwidth : before.length + raw.length = width) :
    RunsIn (ready .pivot (frame base (base + before.length) width 0 raw before.reverse [] rev))
      (ready .pivot
        (frame base (base + width) width 0 [] (before ++ raw).reverse []
          ((terms base before raw).reverse ++ rev))) (raw.length * termClock base width) := by
  induction raw generalizing before rev with
  | nil =>
    have h : before.length = width := by simpa using hwidth
    subst width
    simpa [terms] using (show RunsIn
      (ready .pivot (frame base (base + before.length) before.length 0 [] before.reverse [] rev))
      (ready .pivot (frame base (base + before.length) before.length 0 [] before.reverse [] rev)) 0
      from ⟨EvalsToInTime.refl _ _⟩)
  | cons b raw ih =>
    have h' : (before ++ [b]).length + raw.length = width := by
      simp only [List.length_append, List.length_cons, List.length_nil] at *
      omega
    have run := thenRun (run_term base width before raw rev b hwidth)
      (ih (before ++ [b]) ((term base before b raw).reverse ++ rev) h')
    simpa only [terms, List.append_assoc, List.singleton_append, revAppend, List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm] using run

private theorem restore_input (base width : Nat) (raw rev : List Bool) :
    RunsIn (ready .pivot (frame base (base + width) width 0 [] raw.reverse [] rev))
      (ready .reverseOutput (frame base 0 0 0 raw [] [] rev))
      (1 + (raw.length + 1 + (base + width + 1 + (width + 1)))) := by
  let s := frame base (base + width) width 0 [] raw.reverse [] rev
  let t := scannedBits .restoreInput raw.reverse s
  let u := scannedCount .clearPivot (base + width) t
  have start : step (ready .pivot s) = some (ready (.scanBits .restoreInput) s) := by
    unfold s frame
    machine_step
  have b := bitsRun .restoreInput s
  have c := countRun .clearPivot t
  have d := countRun .clearWidth u
  dsimp only [s, t, u] at b c d
  scans at b c d
  have h := thenRun (one start) (thenRun b (thenRun c d))
  convert h using 2
  same_frame

private theorem reverse_step (s : Tapes) (b : Bool) (unread out : List Bool) :
    step (ready .reverseOutput { s with reversed := b :: unread, output := out }) =
      some (ready .reverseOutput { s with reversed := unread, output := b :: out }) := by machine_step

private theorem reverse_stop (s : Tapes) (out : List Bool) :
    step (ready .reverseOutput { s with reversed := [], output := out }) =
      some (config none { s with reversed := [], output := out }) := by machine_step

private theorem reverse_run (s : Tapes) (unread out : List Bool) :
    RunsIn (ready .reverseOutput { s with reversed := unread, output := out })
      (config none { s with reversed := [], output := unread.reverse ++ out }) (unread.length + 1) := by
  induction unread generalizing out with
  | nil => exact one (reverse_stop s out)
  | cons b unread ih =>
    have h := thenRun (one (reverse_step s b unread out)) (ih (b :: out))
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (unread.length + 1)] using h

private theorem atom_length (wire : Nat) (m : Mask) : (atomBits wire m).length ≤ wire + 7 := by
  rcases m with _ | b
  · simp [atomBits]
  · cases b <;> simp [atomBits, unary]

private theorem args_length (base : Nat) (xs : List Mask) :
    (arguments base xs).length ≤ xs.length * (base + xs.length + 7) := by
  induction xs generalizing base with
  | nil => simp [arguments]
  | cons b xs ih =>
    simp only [arguments, List.length_append, List.length_cons]
    nlinarith only [atom_length base b, ih (base + 1), Nat.zero_le base]

private theorem term_length (base width : Nat) (before after : List Bool) (b : Bool)
    (hwidth : before.length + (b :: after).length = width) :
    (term base before b after).length ≤ termClock base width := by
  have hb : before.length ≤ width := by omega
  have hcnt : (mask before after).length = width := by
    simpa only [mask, List.length_append, List.length_map, List.length_replicate, List.length_cons] using hwidth
  cases b
  · have hp : 0 < (width + 1) * (base + width + 1) := by positivity
    simp only [term, Bool.false_eq_true, ite_false, falseBits, List.length_cons, List.length_nil, termClock]
    calc 3 ≤ 25 * 1 := by decide
      _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hp
  · have ha := args_length base (mask before after)
    rw [hcnt] at ha
    simp only [term, ite_true, List.length_append, pairHeader, andHeader, unary_length, List.length_cons,
      List.length_nil, atomBits, formulaBits, hcnt, termClock]
    nlinarith only [ha, hb, Nat.zero_le (width * base), Nat.zero_le (width * width)]

private theorem terms_length (base width : Nat) (before raw : List Bool)
    (hwidth : before.length + raw.length = width) :
    (terms base before raw).length ≤ raw.length * termClock base width := by
  induction raw generalizing before with
  | nil => simp [terms]
  | cons b raw ih =>
    have h' : (before ++ [b]).length + raw.length = width := by
      simp only [List.length_append, List.length_cons, List.length_nil] at *
      omega
    simpa only [terms, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm] using
      Nat.add_le_add (term_length base width before raw b hwidth) (ih (before ++ [b]) h')

theorem length_bound (base : Nat) (bound : List Bool) :
    (comparisonBits base bound).length ≤ bound.length + 4 + bound.length * termClock base bound.length := by
  have ht := terms_length base bound.length [] bound (by simp)
  simp only [comparisonBits, orHeader, List.length_append, List.length_cons, List.length_nil, unary_length]
  omega

/-- Generate the complete comparison code and restore both the bound word and the
unary base wire. Its clock counts the outer traversal, index scans, and output reversal. -/
theorem run_comparison (base : Nat) (bound : List Bool) :
    Nonempty (EvalsToInTime machine.step (start base bound)
      (some (final base bound)) (timeBound base bound.length)) ∧
      machine.step (final base bound) = none := by
  let width := bound.length
  let r₁ := orHeader.reverse
  let r₂ := (unary width).reverse ++ r₁
  let r₃ := (terms base [] bound).reverse ++ r₂
  have entry : step (ready .start (frame base 0 0 0 bound [] [] [])) =
      some (ready (.scanCount .baseInit) (frame base 0 0 0 bound [] [] r₁)) := by
    unfold frame r₁
    machine_step
  have a := base_init base bound r₁
  have b := disjunction_header base bound r₁
  have c := run_terms base width [] bound r₂ (by simp [width])
  have d := restore_input base width bound r₃
  simp only [List.length_nil, Nat.add_zero, List.nil_append] at c
  have h := thenRun (one entry) (thenRun a (thenRun b (thenRun c d)))
  have output : r₃ = (comparisonBits base bound).reverse := by
    simp only [r₃, r₂, r₁, comparisonBits, width, List.reverse_append, List.append_assoc]
  have frameEq : frame base 0 0 0 bound [] [] [] = baseTapes base bound := by
    simp [frame, baseTapes, Tapes.withBits, Tapes.withCount]
    constructor <;> funext k <;> cases k <;> rfl
  have finish := reverse_run (baseTapes base bound) (comparisonBits base bound).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at finish
  have shaped : ready .reverseOutput (frame base 0 0 0 bound [] [] r₃) =
      ready .reverseOutput { baseTapes base bound with reversed := (comparisonBits base bound).reverse } := by
    rw [← frameEq, ← output]
    rfl
  rw [shaped] at h
  have full := thenRun h finish
  rw [frameEq] at full
  change RunsIn (start base bound) (final base bound) _ at full
  refine ⟨widen full ?_, rfl⟩
  have hlen := length_bound base bound
  dsimp [timeBound, termClock, width] at *
  nlinarith only [hlen, Nat.zero_le (bound.length * base), Nat.zero_le (bound.length ^ 2),
    Nat.zero_le (bound.length ^ 2 * base), Nat.zero_le (bound.length ^ 3)]

private theorem indexed_terms (base : Nat) (before raw : List Bool) :
    terms base before raw =
      (List.finRange raw.length).flatMap fun p =>
        term base (before ++ raw.take p.val) (raw.get p) (raw.drop (p.val + 1)) := by
  induction raw generalizing before with
  | nil => rfl
  | cons b raw ih =>
    simp only [terms, List.length_cons, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
      Fin.val_zero, List.take_zero, List.append_nil, List.get_cons_zero, List.drop_succ_cons,
      List.drop_zero, ih, Fin.val_succ, List.take_succ_cons, List.append_assoc, List.singleton_append]
    rfl

private theorem mask_at (raw : List Bool) (p : Fin raw.length) :
    mask (raw.take p.val) (raw.drop (p.val + 1)) = buildMask .prefix p.val raw := by
  simp only [mask, buildMask, show MaskMode.prefix.entry true = some by rfl,
    show MaskMode.prefix.entry false = (fun _ => none) by rfl, List.map_const', List.length_drop]
  have h : raw.length - (p.val + 1) + 1 = raw.length - p.val := by have := p.isLt; omega
  rw [h]

private theorem term_from_word (base : Nat) {n : Nat} (bits : Fin n → Bool) (p : Fin (List.ofFn bits).length) :
    let i := Fin.cast List.length_ofFn p
    term base ((List.ofFn bits).take p.val) ((List.ofFn bits).get p) ((List.ofFn bits).drop (p.val + 1)) =
      TilingFormulaEncoding.term base bits i := by
  dsimp only
  let i : Fin n := Fin.cast List.length_ofFn p
  have bit : (List.ofFn bits).get p = bits i := List.getElem_ofFn p.isLt
  have pre : ((List.ofFn bits).take p.val).length = i.val := List.length_take_of_le p.isLt.le
  have maskWord : mask ((List.ofFn bits).take p.val) ((List.ofFn bits).drop (p.val + 1)) =
      prefixMask bits i := by
    rw [mask_at]
    exact buildMask_prefix bits i
  rw [term, TilingFormulaEncoding.term, bit, pre, maskWord]
  cases bits i <;> simp [pairHeader, andHeader, falseBits, atomBits, TilingFormulaEncoding.both,
    TilingFormulaEncoding.all, TilingFormulaEncoding.neg, TilingFormulaEncoding.literal,
    TilingFormulaEncoding.wire, List.finRange_succ, List.append_assoc]
  rfl

private theorem finRange_cast (n m : Nat) (h : n = m) :
    (List.finRange n).map (Fin.cast h) = List.finRange m := by subst m; simp

private theorem comparison_ofFn (base n : Nat) (bits : Fin n → Bool) :
    comparisonBits base (List.ofFn bits) = TilingFormulaEncoding.any (TilingFormulaEncoding.term base bits) := by
  rw [comparisonBits, indexed_terms]
  simp only [List.nil_append]
  simp_rw [term_from_word]
  rw [← List.flatMap_map, finRange_cast, List.length_ofFn]
  rfl

theorem comparison_of_word (base : Nat) (raw : List Bool) :
    comparisonBits base raw = TilingFormulaEncoding.comparison base raw.length (readNat raw) := by
  have read : readNat raw = binaryValue raw.get := by
    rw [← readNat_ofFn, List.ofFn_get]
  have fit : ¬ 2 ^ raw.length ≤ readNat raw := by
    rw [read]
    exact Nat.not_le.mpr (binary_bound raw.get)
  let bits := binaryTranscript raw.length (readNat raw)
  have asBits : List.ofFn bits = raw := by
    dsimp only [bits]
    rw [read, encode_binaryValue, List.ofFn_get]
  unfold TilingFormulaEncoding.comparison
  rw [ite_eq_right fit]
  exact (congrArg (comparisonBits base) asBits.symm).trans (comparison_ofFn base raw.length bits)

/-- The timed comparison emits exactly the byte-level formula used by the
tiling circuit for a bound represented in the same number of bits. -/
theorem run_encoded_comparison (base : Nat) (bound : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start base bound) (some c)
        (timeBound base bound.length)) ∧ machine.step c = none ∧
      c.stk .output = TilingFormulaEncoding.comparison base bound.length (readNat bound) ∧
      c.stk (.bits .raw) = bound ∧ c.stk (.count .base) = List.replicate base () := by
  obtain ⟨run, halt⟩ := run_comparison base bound
  exact ⟨_, run, halt, comparison_of_word base bound, rfl, rfl⟩

end NPOracle.GridTiling.TilingComparisonTM
