import Theoretical.Machines.Core.FixedFramedPartTMModel
import Theoretical.Machines.Core.ThresholdEncoding

namespace NPOracle.FixedFramedPartTM

open Turing StateTransition ThresholdEncoding

variable {front : Bool} {w : Nat}

abbrev Runs (front : Bool) (a b : Cfg w) (time : Nat) : Prop :=
  Nonempty (EvalsToInTime (machine front w).step a (some b) time)

theorem one {a b : Cfg w} (step : (machine front w).step a = some b) : Runs front a b 1 :=
  ⟨⟨⟨1, step⟩, le_rfl⟩⟩

theorem follow {a b c : Cfg w} {p q : Nat} (start : Runs front a b p) (finish : Runs front b c q) :
    Runs front a c (p + q) := by
  obtain ⟨start⟩ := start
  obtain ⟨finish⟩ := finish
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (machine front w).step p q _ _ _ start finish⟩

private theorem widen {a b : Cfg w} {p q : Nat} (r : Runs front a b p) (le : p ≤ q) : Runs front a b q := by
  obtain ⟨r⟩ := r
  exact ⟨⟨r.toEvalsTo, r.steps_le_m.trans le⟩⟩

private theorem saved_append (front : Bool) (a b : List Bool) :
    saved front (a ++ b) = saved front a ++ saved front b := by cases front <;> rfl

private theorem saved_nil (front : Bool) : saved front [] = [] := by cases front <;> rfl

local macro "frame_part_step" : tactic =>
  `(tactic| cases front <;> simp [machine, FinTM2.step, TM2.step, TM2.stepAux, instructions, config, pop, push, jump, reject,
    keep, saved, Function.update, *] <;> congr 2 <;> funext k <;> cases k <;> rfl)

private theorem header_bit (t : Tapes) :
    (machine front w).step (config (some .header) {t with input := true :: t.input}) =
      some (config (some .header) {t with length := true :: t.length, reversed := saved front [true] ++ t.reversed}) := by
  frame_part_step

private theorem header_stop (t : Tapes) :
    (machine front w).step (config (some .header) {t with input := false :: t.input}) =
      some (config (some .body) {t with reversed := saved front [false] ++ t.reversed}) := by
  frame_part_step

private theorem word_bit (bit : Bool) (t : Tapes) :
    (machine front w).step (config (some .body) {t with input := bit :: t.input, length := true :: t.length}) =
      some (config (some .body) {t with reversed := saved front [bit] ++ t.reversed}) := by frame_part_step

private theorem word_stop (t : Tapes) :
    (machine front w).step (config (some .body) {t with length := []}) =
      some (config (some (.suffix ⟨w, by omega⟩)) {t with length := []}) := by frame_part_step

private theorem suffix_bit (n : Fin (w + 1)) (nonzero : 0 < n.val) (bit : Bool) (t : Tapes) :
    (machine front w).step (config (some (.suffix n)) {t with input := bit :: t.input}) =
      some (config (some (.suffix ⟨n.val - 1, by have := n.isLt; omega⟩))
        {t with reversed := saved front [bit] ++ t.reversed}) := by frame_part_step

private theorem suffix_stop (t : Tapes) :
    (machine front w).step (config (some (.suffix 0)) t) =
      some (config (some (if front then .restore else .tail)) t) := by frame_part_step

private theorem tail_bit (bit : Bool) (t : Tapes) :
    (machine front w).step (config (some .tail) {t with input := bit :: t.input}) =
      some (config (some .tail) {t with reversed := bit :: t.reversed}) := by frame_part_step

private theorem tail_stop (t : Tapes) :
    (machine front w).step (config (some .tail) {t with input := []}) =
      some (config (some .restore) {t with input := []}) := by frame_part_step

private theorem restore_bit (bit : Bool) (t : Tapes) :
    (machine front w).step (config (some .restore) {t with reversed := bit :: t.reversed}) =
      some (config (some .restore) {t with output := bit :: t.output}) := by frame_part_step

private theorem restore_stop (t : Tapes) :
    (machine front w).step (config (some .restore) {t with reversed := []}) =
      some (config none {t with reversed := []}) := by frame_part_step

private theorem markers (n : Nat) (rest : List Bool) :
    List.replicate n true ++ true :: rest = true :: (List.replicate n true ++ rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

private theorem header_run (n : Nat) (t : Tapes) :
    Runs (w := w) front (config (some .header) {t with input := unary n ++ t.input})
      (config (some .body) {t with
        length := List.replicate n true ++ t.length
        reversed := saved front (unary n).reverse ++ t.reversed}) (n + 1) := by
  induction n generalizing t with
  | zero => exact one (header_stop t)
  | succ n ih =>
    have run := follow (one (header_bit (w := w) (front := front) {t with input := unary n ++ t.input}))
      (ih {t with length := true :: t.length, reversed := saved front [true] ++ t.reversed})
    have grow : unary (n + 1) = true :: unary n := by simp [unary, List.replicate_succ]
    simpa only [grow, List.reverse_cons, saved_append, markers, List.replicate_succ, List.append_assoc, List.cons_append,
      Nat.add_comm 1 (n + 1)] using run

private theorem body_run (word : List Bool) (t : Tapes) :
    Runs (w := w) front (config (some .body) {t with input := word ++ t.input, length := List.replicate word.length true})
      (config (some (.suffix ⟨w, by omega⟩)) {t with length := [], reversed := saved front word.reverse ++ t.reversed})
      (word.length + 1) := by
  induction word generalizing t with
  | nil =>
    simpa only [saved_nil, List.nil_append, List.reverse_nil, List.length_nil, List.replicate_zero] using
      (one (word_stop (w := w) (front := front) t))
  | cons bit word ih =>
    have run := follow (one (word_bit (w := w) (front := front) bit
        {t with input := word ++ t.input, length := List.replicate word.length true}))
      (ih {t with reversed := saved front [bit] ++ t.reversed})
    simpa only [List.cons_append, List.length_cons, List.replicate_succ, List.reverse_cons, saved_append, List.append_assoc,
      Nat.add_comm 1 (word.length + 1)] using run

private theorem fixed_run (bits : List Bool) (fit : bits.length ≤ w) (t : Tapes) :
    Runs (w := w) front (config (some (.suffix ⟨bits.length, by omega⟩)) {t with input := bits ++ t.input})
      (config (some (if front then .restore else .tail)) {t with reversed := saved front bits.reverse ++ t.reversed})
      (bits.length + 1) := by
  induction bits generalizing t with
  | nil =>
    have zero : (⟨0, Nat.zero_lt_succ w⟩ : Fin (w + 1)) = 0 := Fin.ext (by simp)
    simpa only [saved_nil, List.nil_append, List.reverse_nil, List.length_nil, zero] using
      (one (suffix_stop (w := w) (front := front) t))
  | cons bit bits ih =>
    have h : bits.length ≤ w := by simp only [List.length_cons] at fit; omega
    let i : Fin (w + 1) := ⟨(bit :: bits).length, by omega⟩
    have step := suffix_bit (front := front) i (by simp [i]) bit {t with input := bits ++ t.input}
    have next : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (w + 1)) = ⟨bits.length, by omega⟩ := by
      apply Fin.ext
      simp [i]
    rw [next] at step
    have run := follow (one step) (ih h {t with reversed := saved front [bit] ++ t.reversed})
    simpa only [i, List.cons_append, List.length_cons, List.reverse_cons, saved_append, List.append_assoc,
      Nat.add_comm 1 (bits.length + 1)] using run

private theorem tail_run (bits : List Bool) (t : Tapes) :
    Runs (w := w) front (config (some .tail) {t with input := bits})
      (config (some .restore) {t with input := [], reversed := bits.reverse ++ t.reversed}) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (tail_stop t)
  | cons bit bits ih =>
    have run := follow (one (tail_bit (w := w) (front := front) bit {t with input := bits}))
      (ih {t with reversed := bit :: t.reversed})
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (bits.length + 1)] using run

private theorem restore_run (bits : List Bool) (t : Tapes) :
    Runs (w := w) front (config (some .restore) {t with reversed := bits})
      (config none {t with reversed := [], output := bits.reverse ++ t.output}) (bits.length + 1) := by
  induction bits generalizing t with
  | nil => exact one (restore_stop t)
  | cons bit bits ih =>
    have run := follow (one (restore_bit (w := w) (front := front) bit {t with reversed := bits}))
      (ih {t with output := bit :: t.output})
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (bits.length + 1)] using run

theorem input_config (front : Bool) (w : Nat) (bits : List Bool) :
    initList (machine front w) bits = config (some .header) {input := bits} := by
  refine congrArg (TM2.Cfg.mk (some (.header : Label w)) (none : Option Bool)) ?_
  funext k; cases k <;> rfl

/-- For a unary-framed word and a known-width tape, the selected
component is computed by a real finite machine in linear time. -/
theorem part_run (front : Bool) (word tape tail : List Bool) :
    ∃ c : Cfg tape.length, Runs front (initList (machine front tape.length) (unary word.length ++ word ++ tape ++ tail)) c
      (2 * (unary word.length ++ word ++ tape ++ tail).length + 5) ∧ c.l = none ∧
      c.stk .output = if front then unary word.length ++ word ++ tape else tail := by
  let base := unary word.length ++ word ++ tape
  let width := tape.length
  have a := header_run (w := width) (front := front) word.length {input := word ++ tape ++ tail}
  have b := body_run (w := width) (front := front) word {input := tape ++ tail, reversed := saved front (unary word.length).reverse}
  have c := fixed_run (w := width) (front := front) tape le_rfl
    {input := tail, reversed := saved front word.reverse ++ saved front (unary word.length).reverse}
  simp only [List.append_nil, List.append_assoc] at a b c
  have core := follow (follow a b) c
  cases front with
  | false =>
    have d := tail_run (front := false) (w := width) tail {}
    have e := restore_run (front := false) (w := width) tail.reverse {}
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at d e
    have actual := follow (follow core d) e
    refine ⟨config none {output := tail}, ?_, rfl, rfl⟩
    rw [input_config]
    refine widen (by simpa only [List.append_assoc] using actual) ?_
    simp only [List.length_append, unary_length]
    omega
  | true =>
    have e := restore_run (front := true) (w := width) base.reverse {input := tail}
    simp only [base, List.reverse_append, List.reverse_reverse, List.append_nil,
      List.append_assoc] at e
    have actual := follow core e
    refine ⟨config none {input := tail, output := base}, ?_, rfl, rfl⟩
    rw [input_config]
    refine widen (by simpa only [base, List.append_assoc] using actual) ?_
    simp only [List.length_append, List.length_reverse, unary_length]
    omega

end NPOracle.FixedFramedPartTM
