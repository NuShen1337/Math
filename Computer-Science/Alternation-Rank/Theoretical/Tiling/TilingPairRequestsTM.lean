import Theoretical.Tiling.TilingPairRequestsTMModel

namespace NPOracle.GridTiling.TilingPairRequestsTM

open Turing StateTransition ThresholdEncoding

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (x y : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step x (some y) n)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {x y z : Cfg} {p q : Nat} (a : RunsIn x y p) (b : RunsIn y z q) :
    RunsIn x z (p + q) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q x y (some z) a b⟩

private theorem widen {x y : Cfg} {p q : Nat} (a : RunsIn x y p) (h : p ≤ q) : RunsIn x y q := by
  obtain ⟨a⟩ := a
  exact ⟨⟨a.toEvalsTo, a.steps_le_m.trans h⟩⟩

local macro "pair_step" : tactic =>
  `(tactic| simp [step, ready, config, instructions, jump, TM2.step, TM2.stepAux, Function.update] <;>
    funext k <;> cases k <;> rfl)

private theorem next_row (s : Tapes) (flag : Bool) (rows : List Bool) :
    step (ready .row false { s with rows := flag :: rows }) = some (ready .cell flag { s with rows }) := by pair_step

private theorem last_row (s : Tapes) :
    step (ready .row false { s with rows := [] }) = some (ready .finish false { s with rows := [] }) := by pair_step

private theorem next_cell (s : Tapes) (flag allowed target : Bool) (rules columns : List Bool) :
    step (ready .cell flag { s with rules := allowed :: rules, columns := target :: columns }) =
      some (ready .cell flag { s with
        rules, columns, saved := target :: s.saved
        reversed := (.forbidden allowed flag (!target)) :: s.reversed }) := by pair_step

private theorem last_cell (s : Tapes) (flag : Bool) :
    step (ready .cell flag { s with columns := [] }) = some (ready .restore flag { s with columns := [] }) := by
  pair_step

private theorem cells_run (s : Tapes) (flag : Bool) (rules columns : List Bool) (len : rules.length = columns.length) :
    RunsIn (ready .cell flag { s with rules := rules ++ s.rules, columns })
      (ready .restore flag { s with
        columns := []
        saved := columns.reverse ++ s.saved
        reversed := (({ source := flag, rules } : Row).requests columns).reverse ++ s.reversed })
      (columns.length + 1) := by
  induction columns generalizing rules s with
  | nil =>
    have h : rules = [] := List.length_eq_zero_iff.mp len
    subst rules
    exact one (last_cell s flag)
  | cons target columns ih =>
    cases rules with
    | nil => simp at len
    | cons b rules =>
      have fit : rules.length = columns.length := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using len
      have a := one (next_cell s flag b target (rules ++ s.rules) columns)
      have z := ih { s with saved := target :: s.saved, reversed := (.forbidden b flag (!target)) :: s.reversed } rules fit
      simpa only [Row.requests, List.zipWith_cons_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.cons_append, List.nil_append, List.length_cons, Nat.add_comm 1 (columns.length + 1)]
        using thenRun a z

private theorem restore_bit (s : Tapes) (flag b : Bool) (xs : List Bool) :
    step (ready .restore flag { s with saved := b :: xs }) =
      some (ready .restore flag { s with saved := xs, columns := b :: s.columns }) := by pair_step

private theorem restore_end (s : Tapes) (flag : Bool) :
    step (ready .restore flag { s with saved := [] }) = some (ready .row false { s with saved := [] }) := by
  pair_step

private theorem restore_run (s : Tapes) (flag : Bool) (xs : List Bool) :
    RunsIn (ready .restore flag { s with saved := xs })
      (ready .row false { s with saved := [], columns := xs.reverse ++ s.columns }) (xs.length + 1) := by
  induction xs generalizing s with
  | nil => exact one (restore_end s flag)
  | cons b xs ih =>
    have h := thenRun (one (restore_bit s flag b xs)) (ih { s with columns := b :: s.columns })
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (xs.length + 1)] using h

private theorem row_run (s : Tapes) (r : Row) (hlen : r.rules.length = s.columns.length) (hs : s.saved = []) :
    RunsIn (ready .row false { s with rows := r.source :: s.rows, rules := r.rules ++ s.rules })
      (ready .row false { s with reversed := (r.requests s.columns).reverse ++ s.reversed })
      (2 * s.columns.length + 3) := by
  have a := one (next_row { s with rules := r.rules ++ s.rules } r.source s.rows)
  have b := cells_run s r.source r.rules s.columns hlen
  have c := restore_run { s with columns := [], reversed := (r.requests s.columns).reverse ++ s.reversed }
    r.source s.columns.reverse
  simp only [hs, List.reverse_reverse, List.length_reverse, List.append_nil] at a b c
  have h := thenRun a (thenRun b c)
  have clock : 1 + (s.columns.length + 1 + (s.columns.length + 1)) = 2 * s.columns.length + 3 := by omega
  rw [clock] at h
  cases s
  simp_all only

private theorem rows_run (s : Tapes) (rows : List Row) (hs : s.saved = [])
    (h : ∀ r ∈ rows, r.rules.length = s.columns.length) :
    RunsIn (ready .row false { s with rows := rows.map Row.source, rules := rows.flatMap Row.rules ++ s.rules })
      (ready .finish false { s with rows := [], reversed := (rows.flatMap (Row.requests s.columns)).reverse ++ s.reversed })
      (rows.length * (2 * s.columns.length + 3) + 1) := by
  induction rows generalizing s with
  | nil => simpa using one (last_row s)
  | cons r rows ih =>
    let s₀ := { s with rows := rows.map Row.source, rules := rows.flatMap Row.rules ++ s.rules }
    have a := row_run s₀ r (h r List.mem_cons_self) hs
    have b := ih { s with reversed := (r.requests s.columns).reverse ++ s.reversed } hs
      (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have run := thenRun a b
    have clock : 2 * s.columns.length + 3 + (rows.length * (2 * s.columns.length + 3) + 1) =
        (rows.length + 1) * (2 * s.columns.length + 3) + 1 := by rw [Nat.add_mul]; omega
    rw [clock] at run
    simpa only [s₀, List.flatMap_cons, List.map_cons, List.reverse_append, List.append_assoc,
      List.length_cons] using run

private theorem finish_bit (s : Tapes) (b : TilingLocalTestTM.Test) (xs out : List TilingLocalTestTM.Test) :
    step (ready .finish false { s with reversed := b :: xs, output := out }) =
      some (ready .finish false { s with reversed := xs, output := b :: out }) := by pair_step

private theorem finish_end (s : Tapes) :
    step (ready .finish false { s with reversed := [] }) = some (config none false { s with reversed := [] }) := by
  pair_step

private theorem finish_run (s : Tapes) (xs out : List TilingLocalTestTM.Test) :
    RunsIn (ready .finish false { s with reversed := xs, output := out })
      (config none false { s with reversed := [], output := xs.reverse ++ out }) (xs.length + 1) := by
  induction xs generalizing out with
  | nil => exact one (finish_end { s with output := out })
  | cons b xs ih =>
    have h := thenRun (one (finish_bit s b xs out)) (ih (b :: out))
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (xs.length + 1)] using h

private theorem requests_count (rows : List Row) (columns : List Bool)
    (h : ∀ r ∈ rows, r.rules.length = columns.length) :
    (rows.flatMap (Row.requests columns)).length = rows.length * columns.length := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    have hr := h r List.mem_cons_self
    simp only [List.flatMap_cons, List.length_append, Row.requests, List.length_zipWith, hr, min_self,
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj)), List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- A single finite machine scans the compatibility table in row-major
order and adds the source and target equality bits to each entry. -/
theorem run_pair_requests (rows : List Row) (columns tail : List Bool)
    (h : ∀ r ∈ rows, r.rules.length = columns.length) :
    Nonempty (EvalsToInTime machine.step (start rows columns tail) (some (final rows columns tail))
      (timeBound rows.length columns.length)) ∧ machine.step (final rows columns tail) = none := by
  let s : Tapes := { columns, rules := tail }
  have a := rows_run s rows rfl h
  have b := finish_run s (rows.flatMap (Row.requests columns)).reverse []
  dsimp only [s] at a b
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at a b
  refine ⟨widen (thenRun a b) ?_, rfl⟩
  rw [requests_count rows columns h]
  unfold timeBound
  nlinarith only [Nat.zero_le (rows.length * columns.length)]

private theorem row_major {α : Type} {d : Nat} (field : Fin d → Fin d → α) :
    List.ofFn (fun i : Fin (d*d) => field (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) =
      (List.finRange d).flatMap fun a => List.ofFn (field a) := by
  rw [List.ofFn_mul]
  simp only [List.ofFn_eq_map, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro a _
  apply List.map_congr_left
  intro b _
  have index : (⟨a.val * d + b.val, by
    have z := Nat.add_lt_add_left b.isLt (a.val * d)
    exact z.trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d a.isLt)⟩ : Fin (d*d)) =
      finProdFinEquiv (a, b) := by
    apply Fin.ext
    change a.val * d + b.val = b.val + d * a.val
    ac_rfl
  rw [index, Equiv.symm_apply_apply]

private theorem grid_rules {w d : Nat} (T : Instance w d) (m : Matching) (tile : Fin d) :
    (gridRows T m tile).flatMap Row.rules = encodeTable (permitted T m.1) := by
  simp only [gridRows, List.flatMap_map, encodeTable]
  exact (row_major (permitted T m.1)).symm

private theorem grid_requests {w d : Nat} (T : Instance w d) (m : Matching) (tile : Fin d) :
    (gridRows T m tile).flatMap (Row.requests (equalityFlags tile)) = gridRequests T m tile := by
  unfold gridRequests
  rw [gridRows, List.flatMap_map]
  change _ = List.ofFn (fun slot : Fin (d*d) =>
    TilingLocalTestTM.Test.forbidden (permitted T m.1 (finProdFinEquiv.symm slot).1 (finProdFinEquiv.symm slot).2)
      (tile == (finProdFinEquiv.symm slot).1) (!(tile == (finProdFinEquiv.symm slot).2)))
  rw [row_major (fun a b => TilingLocalTestTM.Test.forbidden (permitted T m.1 a b) (tile == a) (!(tile == b)))]
  apply List.flatMap_congr
  intro a _
  simp only [Row.requests, equalityFlags]
  apply List.ext_getElem
  · simp
  · intro j hx hy
    simp [List.getElem_zipWith]

/-- Read the raw row-major permission bits, pair them with tile equality
flags, preserve the input suffix, and produce the compatibility tests in
exactly the order of the source table for the selected matching. -/
theorem run_grid_requests {w d : Nat} (T : Instance w d) (m : Matching) (tile : Fin d) (tail : List Bool) :
    ∃ last, Nonempty (EvalsToInTime machine.step (gridStart T m tile tail)
        (some last) (timeBound d d)) ∧ machine.step last = none ∧
      last.stk .output = gridRequests T m tile ∧ last.stk .rules = tail := by
  have fit : ∀ r ∈ gridRows T m tile, r.rules.length = (equalityFlags tile).length := by
    intro r hr
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    simp [equalityFlags]
  obtain ⟨run, halt⟩ := run_pair_requests (gridRows T m tile) (equalityFlags tile) tail fit
  have entry : start (gridRows T m tile) (equalityFlags tile) tail = gridStart T m tile tail := by
    have flags : (gridRows T m tile).map Row.source = equalityFlags tile := by
      simp [gridRows, equalityFlags, List.ofFn_eq_map, List.map_map]
    simp only [start, gridStart, flags, grid_rules]
  rw [entry] at run
  simp only [gridRows, equalityFlags, List.length_map, List.length_finRange, List.length_ofFn] at run
  exact ⟨_, run, halt, grid_requests T m tile, rfl⟩

end NPOracle.GridTiling.TilingPairRequestsTM
