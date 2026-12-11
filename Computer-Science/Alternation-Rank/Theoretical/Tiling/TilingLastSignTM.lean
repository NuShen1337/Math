import Theoretical.Tiling.TilingLastSignTMModel
import Theoretical.Tiling.TilingActualFields

namespace NPOracle.GridTiling.TilingLastSignTM

open Turing StateTransition

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (a b : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step a (some b) n)

private theorem one {a b : Cfg} (h : step a = some b) : RunsIn a b 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩

private theorem follow {a b c : Cfg} {m n : Nat} (h : RunsIn a b m) (k : RunsIn b c n) :
    RunsIn a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step m n a b (some c) h k⟩

private theorem widen {a b : Cfg} {m n : Nat} (h : RunsIn a b m) (le : m ≤ n) :
    RunsIn a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

private def afterRestore (negative last : Bool) : Option Label :=
  if last then if negative then none else some (.row true) else some (.row negative)

private def rowCount (s : Tapes) (negative : Bool) (units : List Unit) : Tapes :=
  { s with rows := Function.update s.rows negative units }

local macro "last_sign_step" : tactic =>
  `(tactic| simp [step, TM2.step, instructions, popUnit, ready, config, rowSlot, jump,
    emit, TM2.stepAux, rowCount, afterRestore, Function.update] <;> congr <;>
    funext k <;> cases k <;> rfl)

private theorem repeat_cons {A : Type} (n : Nat) (a : A) (tail : List A) :
    List.replicate n a ++ a :: tail = a :: (List.replicate n a ++ tail) := by
  rw [← show [a] ++ tail = a :: tail from rfl, ← List.append_assoc, ← List.replicate_succ',
    List.replicate_succ, List.cons_append]

private theorem restore_bit (neg last : Bool) (s : Tapes) :
    step (ready (.restore neg last) { s with scratch := () :: s.scratch }) =
      some (ready (.restore neg last) { s with width := () :: s.width }) := by
  cases neg <;> cases last <;> last_sign_step

private theorem restore_end (neg last : Bool) (s : Tapes) :
    step (ready (.restore neg last) { s with scratch := [] }) =
      some (config (afterRestore neg last) { s with scratch := [] }) := by
  cases neg <;> cases last <;> last_sign_step

private theorem restore_run (neg last : Bool) (source : List Unit) (s : Tapes) :
    RunsIn (ready (.restore neg last) { s with scratch := source })
      (config (afterRestore neg last) { s with width := source.reverse ++ s.width, scratch := [] })
      (source.length+1) := by
  induction source generalizing s with
  | nil => exact one (restore_end neg last s)
  | cons u source ih =>
    cases u
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (source.length+1)] using
      follow (one (restore_bit neg last { s with scratch := source })) (ih { s with width := () :: s.width })

private theorem col_bit (neg : Bool) (bit : Bool) (s : Tapes) :
    step (ready (.col neg) { s with width := () :: s.width, source := bit :: s.source }) =
      some (ready (.col neg) { s with reverse := bit :: s.reverse, scratch := () :: s.scratch }) := by
  cases neg <;> cases bit <;> last_sign_step

private theorem col_end (neg : Bool) (s : Tapes) :
    step (ready (.col neg) { s with width := [] }) =
      some (ready (.restore neg false) { s with width := [], reverse := false :: s.reverse }) := by
  cases neg <;> last_sign_step

private theorem col_run (neg : Bool) (word : List Bool) (s : Tapes) :
    RunsIn (ready (.col neg) { s with width := List.replicate word.length (), source := word ++ s.source })
      (ready (.restore neg false) { s with
        width := []
        reverse := (word ++ [false]).reverse ++ s.reverse
        scratch := List.replicate word.length () ++ s.scratch }) (word.length+1) := by
  induction word generalizing s with
  | nil => exact one (col_end neg s)
  | cons b word ih =>
    simpa only [List.length_cons, List.cons_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.nil_append, List.replicate_succ, repeat_cons, Nat.add_comm 1 (word.length+1)] using
      follow (one (col_bit neg b { s with width := List.replicate word.length (), source := word ++ s.source }))
        (ih { s with reverse := b :: s.reverse, scratch := () :: s.scratch })

private theorem extra_bit (neg : Bool) (s : Tapes) :
    step (ready (.extra neg) { s with width := () :: s.width }) =
      some (ready (.extra neg) { s with reverse := true :: s.reverse, scratch := () :: s.scratch }) := by
  cases neg <;> last_sign_step

private theorem extra_end (neg : Bool) (s : Tapes) :
    step (ready (.extra neg) { s with width := [] }) =
      some (ready (.restore neg true) { s with width := [], reverse := false :: s.reverse }) := by
  cases neg <;> last_sign_step

private theorem extra_run (neg : Bool) (n : Nat) (s : Tapes) :
    RunsIn (ready (.extra neg) { s with width := List.replicate n () })
      (ready (.restore neg true) { s with
        width := []
        reverse := (List.replicate n true ++ [false]).reverse ++ s.reverse
        scratch := List.replicate n () ++ s.scratch }) (n+1) := by
  induction n generalizing s with
  | zero => exact one (extra_end neg s)
  | succ n ih =>
    simpa only [List.replicate_succ, List.cons_append, List.reverse_cons,
      List.append_assoc, List.singleton_append, List.nil_append, repeat_cons, Nat.add_comm 1 (n+1)] using
      follow (one (extra_bit neg { s with width := List.replicate n () }))
        (ih { s with reverse := true :: s.reverse, scratch := () :: s.scratch })

private theorem row_more (neg : Bool) (s : Tapes) :
    step (ready (.row neg) (rowCount s neg (() :: s.rows neg))) = some (ready (.col neg) s) := by
  cases neg <;> last_sign_step

private theorem row_end (neg : Bool) (s : Tapes) (empty : s.rows neg = []) :
    step (ready (.row neg) s) = some (ready (.extra neg) s) := by
  cases neg <;> simp [step, TM2.step, instructions, popUnit, ready, config, rowSlot, jump, TM2.stepAux, empty]

private theorem count_bit (s : Tapes) :
    step (ready .count { s with width := () :: s.width }) =
      some (ready .count { s with rows := fun neg => () :: s.rows neg, scratch := () :: s.scratch }) := by
  last_sign_step

private theorem count_end (s : Tapes) :
    step (ready .count { s with width := [] }) = some (ready (.restore false false) { s with width := [] }) := by
  last_sign_step

private theorem count_run (n : Nat) (s : Tapes) :
    RunsIn (ready .count { s with width := List.replicate n () })
      (ready (.restore false false) { s with
        width := []
        rows := fun neg => List.replicate n () ++ s.rows neg
        scratch := List.replicate n () ++ s.scratch }) (n+1) := by
  induction n generalizing s with
  | zero => exact one (count_end s)
  | succ n ih =>
    simpa only [List.replicate_succ, List.cons_append, repeat_cons,
      Nat.add_comm 1 (n+1)] using
      follow (one (count_bit { s with width := List.replicate n () }))
        (ih { s with rows := fun neg => () :: s.rows neg, scratch := () :: s.scratch })

private theorem rowCount_replace (s : Tapes) (neg : Bool) (old new : List Unit) :
    rowCount (rowCount s neg old) neg new = rowCount s neg new := by
  cases s
  simp [rowCount, Function.update_idem]

private theorem finish_rows (neg : Bool) (width count : Nat) (s : Tapes)
    (rest : count*width ≤ s.source.length) :
    let padded := TilingActualFields.padRows width count s.source
    RunsIn (ready (.row neg) (rowCount { s with width := List.replicate width (), scratch := [] }
      neg (List.replicate count ())))
      (config (afterRestore neg true) (rowCount { s with
        width := List.replicate width ()
        scratch := []
        source := padded.2
        reverse := padded.1.reverse ++ s.reverse } neg [])) ((count+1)*(2*width+3)) := by
  induction count generalizing s with
  | zero =>
    let r := rowCount s neg []
    let readyExtra : Tapes := { r with width := List.replicate width (), scratch := [] }
    have start := one (row_end neg readyExtra (by simp [readyExtra, r, rowCount]))
    have extra := extra_run neg width { r with scratch := [] }
    let word := List.replicate width true ++ [false]
    have restore := restore_run neg true (List.replicate width ())
      { r with width := [], reverse := word.reverse ++ r.reverse }
    simp only [List.length_replicate, List.reverse_replicate, List.append_nil] at restore
    have ending := follow start (follow extra (by simpa only [List.append_nil] using restore))
    have clock : 1 + ((width+1)+(width+1)) = (0+1)*(2*width+3) := by omega
    rw [clock] at ending
    simpa only [readyExtra, r, word, TilingActualFields.padRows, List.reverse_replicate,
      List.append_nil, List.length_replicate, List.replicate_zero, rowCount] using ending
  | succ count ih =>
    let oldRowWord := s.source.take width
    let tail := s.source.drop width
    let r := rowCount s neg (List.replicate count ())
    let beforeCol : Tapes := { r with width := List.replicate width (), scratch := [] }
    have prefixLen : oldRowWord.length = width := by
      change (s.source.take width).length = width
      rw [List.length_take, min_eq_left]
      rw [Nat.succ_mul] at rest
      omega
    have split : oldRowWord ++ tail = s.source := List.take_append_drop _ _
    have start := one (row_more neg beforeCol)
    have col := col_run neg oldRowWord { r with source := tail, scratch := [] }
    rw [prefixLen, split, List.append_nil] at col
    let word := oldRowWord ++ [false]
    have restore := restore_run neg false (List.replicate width ())
      { r with width := [], source := tail, reverse := word.reverse ++ r.reverse }
    simp only [List.length_replicate, List.reverse_replicate, List.append_nil, afterRestore, Bool.false_eq_true,
      ite_false] at restore
    have tailFits : count*width ≤ tail.length := by
      rw [show tail.length = s.source.length-width by simp [tail], Nat.succ_mul] at *
      omega
    have more := ih { s with source := tail, reverse := word.reverse ++ s.reverse } tailFits
    have ending := follow start (follow col (follow restore more))
    have clock : 1 + ((width+1)+((width+1)+((count+1)*(2*width+3)))) =
        (count+1+1)*(2*width+3) := by ring
    rw [clock] at ending
    simp only [beforeCol, r, rowCount, Function.update_self] at ending
    simpa only [word, oldRowWord, tail, r, rowCount, Function.update_idem, List.replicate_succ,
      TilingActualFields.padRows, List.reverse_append,
      List.append_assoc] using ending

theorem run_signs (n : Nat) (word base : List Bool) (full : word.length = 2*(n*n)) :
    let start := ready .count { width := List.replicate n (), source := word, reverse := base }
    let done := config none { width := List.replicate n (), reverse := (TilingActualFields.signs n word).reverse ++ base }
    Nonempty (EvalsToInTime machine.step start (some done) (8*(n+1)^2)) := by
  let start : Tapes := { source := word, reverse := base }
  let copied : Tapes := { start with rows := fun _ => List.replicate n () }
  have copy : RunsIn (ready .count { start with width := List.replicate n () })
      (ready (.restore false false) { copied with scratch := List.replicate n () }) (n+1) := by
    simpa [start, copied] using count_run n start
  have reset : RunsIn (ready (.restore false false) { copied with scratch := List.replicate n () })
      (ready (.row false) { copied with width := List.replicate n () }) (n+1) := by
    simpa [start, copied, afterRestore, ready] using restore_run false false (List.replicate n ()) copied
  have toSigns := follow copy reset
  have first := finish_rows false n n (rowCount start true (List.replicate n ())) (by
    simp [rowCount, start, full]
    omega)
  let positive := TilingActualFields.padRows n n word
  have suffix (k width : Nat) (xs : List Bool) : (TilingActualFields.padRows width k xs).2 = xs.drop (k*width) := by
    induction k generalizing xs with
    | zero => simp [TilingActualFields.padRows]
    | succ k ih => simp [TilingActualFields.padRows, ih, List.drop_drop, Nat.succ_mul, Nat.add_comm]
  have rightFits : n*n ≤ positive.2.length := by
    simp [positive, suffix, full]
    omega
  have second := finish_rows true n n
    { source := positive.2, reverse := positive.1.reverse ++ base } rightFits
  simp only [rowCount, afterRestore, Bool.false_eq_true, ite_false, ite_true, start] at toSigns first second
  have both := follow toSigns (follow first second)
  have empty : (TilingActualFields.padRows n n positive.2).2 = [] := by
    simp [positive, suffix, List.drop_eq_nil_of_le, full, Nat.two_mul]
  have clock : (n+1+(n+1))+((n+1)*(2*n+3)+(n+1)*(2*n+3)) ≤ 8*(n+1)^2 := by
    ring_nf
    omega
  change RunsIn _ _ _
  simpa [TilingActualFields.signs, positive, empty, List.reverse_append, List.append_assoc] using widen both clock

end NPOracle.GridTiling.TilingLastSignTM
