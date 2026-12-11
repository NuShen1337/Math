import Theoretical.Tiling.TilingInputTMModel
import Theoretical.Rank.RankHeaderTM
import Theoretical.Machines.Core.TimedMachine

namespace NPOracle.GridTiling.TilingInputTM

open Turing StateTransition
open ThresholdEncoding (unary readUnary)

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

private abbrev HeaderCfg := TM2.Cfg RankHeaderTM.Alphabet RankHeaderTM.Label RankHeaderTM.Register

private def tableImage (work : Work) (h : HeaderCfg) : Cfg :=
  config (some (h.l.elim .afterTables Label.header)) { clear with header := h.var } work h.stk

private def tableFinal (work : Work) (h : HeaderCfg) : Cfg :=
  config none { clear with accepted := h.var.accepted } work h.stk

private theorem header_update (work : Work) (tapes : ∀ k, List (RankHeaderTM.Alphabet k))
    (k : RankHeaderTM.Stack) (word : List (RankHeaderTM.Alphabet k)) :
    Function.update (stores work tapes) (.header k) word = stores work (Function.update tapes k word) := by
  funext j
  cases j with
  | header j =>
    by_cases e : j = k
    · subst j; simp [stores]
    · have ne : Stack.header j ≠ .header k := fun h => e (Stack.header.inj h)
      simp [stores, Function.update_of_ne ne, Function.update_of_ne e]
  | _ => simp [stores, Function.update]

private theorem table_aux (work : Work) (p : RankHeaderTM.Code) (r : RankHeaderTM.Register)
    (tapes : ∀ k, List (RankHeaderTM.Alphabet k)) :
    TM2.stepAux (liftTableCode p) { clear with header := r } (stores work tapes) =
      tableImage work (TM2.stepAux p r tapes) := by
  induction p generalizing r tapes with
  | push k f rest ih =>
    simp only [liftTableCode, TM2.stepAux]
    exact (congrArg (TM2.stepAux (liftTableCode rest) _) (header_update work tapes k (f r :: tapes k))).trans (ih _ _)
  | peek k f rest ih => exact ih _ _
  | pop k f rest ih =>
    simp only [liftTableCode, TM2.stepAux]
    exact (congrArg (TM2.stepAux (liftTableCode rest) _) (header_update work tapes k (tapes k).tail)).trans (ih _ _)
  | load f rest ih => exact ih _ _
  | branch f yes no hy hn => cases h : f r <;> simp [liftTableCode, h, hy, hn]
  | goto f => rfl
  | halt => rfl

private theorem table_step (work : Work) {a b : HeaderCfg} (h : RankHeaderTM.machine.step a = some b) :
    step (tableImage work a) = some (tableImage work b) := by
  cases a with
  | mk l r tapes =>
    cases l with
    | none => cases h
    | some l =>
      change some (TM2.stepAux (RankHeaderTM.instructions l) r tapes) = some b at h
      cases h
      exact congrArg some (table_aux work _ r tapes)

private theorem stop_tables (work : Work) {c : HeaderCfg} (h : RankHeaderTM.machine.step c = none) :
    step (tableImage work c) = some (tableFinal work c) := by
  cases c with
  | mk l r tapes => cases l with | none => rfl | some _ => cases h

private theorem result_tables (work : Work) (c : HeaderCfg) :
    result (tableFinal work c) = (RankHeaderTM.result c).map
      (fun h => ⟨h.queries, work.corner.length, h.signs, h.circuits⟩) := by
  cases h : c.var.accepted <;> simp [result, tableFinal, config, stores, RankHeaderTM.result, h]
  rfl

private def counters (d : Nat) (rest : List Bool) : RankHeaderTM.Stacks :=
  let count := List.replicate d ()
  { source := rest, width := count, positiveRows := count, negativeRows := count }

private def cornerWork (seen remaining : Nat) : Work :=
  ⟨List.replicate seen (), List.replicate remaining ()⟩

private def scanTiles (d : Nat) (rest : List Bool) : Cfg :=
  ready .tiles (cornerWork 0 d) (counters d rest)

private def scanCorner (d seen remaining : Nat) (rest : List Bool) : Cfg :=
  ready .corner (cornerWork seen remaining) (counters d rest)

private def rejectedAt (c : Cfg) : Cfg := ⟨none, clear, Function.update c.stk (.header .source) (c.stk (.header .source)).tail⟩

local macro "input_step" : tactic =>
  `(tactic| simp [step, scanTiles, scanCorner, ready, config, stores, instructions, jump, reject, clear,
    counters, cornerWork, tableImage, RankHeaderTM.ready, RankHeaderTM.config, RankHeaderTM.tablesStart,
    RankHeaderTM.clear, rejectedAt, List.replicate_succ, TM2.step, TM2.stepAux, Function.update] <;>
    congr <;> funext k <;> cases k with | header k => cases k <;> rfl | _ => rfl)

private theorem tile_bit (d : Nat) (rest : List Bool) :
    step (scanTiles d (true :: rest)) = some (scanTiles (d + 1) rest) := by input_step

private theorem tile_end (d : Nat) (rest : List Bool) :
    step (scanTiles d (false :: rest)) = some (scanCorner d 0 d rest) := by input_step

private theorem tile_reject (d : Nat) :
    step (scanTiles d []) = some (rejectedAt (scanTiles d [])) := by input_step

private theorem corner_bit (d seen remaining : Nat) (rest : List Bool) :
    step (scanCorner d seen (remaining + 1) (true :: rest)) = some (scanCorner d (seen + 1) remaining rest) := by input_step

private theorem corner_end (d seen remaining : Nat) (rest : List Bool) :
    step (scanCorner d seen (remaining + 1) (false :: rest)) =
      some (tableImage (cornerWork seen (remaining + 1)) (RankHeaderTM.tablesStart d rest)) := by input_step

private theorem corner_empty (d seen remaining : Nat) :
    step (scanCorner d seen remaining []) = some (rejectedAt (scanCorner d seen remaining [])) := by
  cases remaining <;> input_step

private theorem corner_exhausted (d seen : Nat) (rest : List Bool) :
    step (scanCorner d seen 0 rest) = some (rejectedAt (scanCorner d seen 0 rest)) := by input_step

private theorem tiles_prefix (n seen : Nat) (tail : List Bool) :
    RunsIn (scanTiles seen (List.replicate n true ++ tail)) (scanTiles (seen + n) tail) n := by
  induction n generalizing seen with
  | zero => exact ⟨EvalsToInTime.refl step _⟩
  | succ n ih =>
    have h := thenRun (one (tile_bit seen (List.replicate n true ++ tail))) (ih (seen + 1))
    simpa only [List.replicate_succ, List.cons_append, Nat.add_comm 1 n, Nat.add_assoc] using! h

private theorem corners_prefix (d n seen remaining : Nat) (tail : List Bool) :
    RunsIn (scanCorner d seen (n + remaining) (List.replicate n true ++ tail))
      (scanCorner d (seen + n) remaining tail) n := by
  induction n generalizing seen with
  | zero =>
    simpa only [Nat.zero_add, Nat.add_zero, List.replicate_zero, List.nil_append] using!
      (show RunsIn (scanCorner d seen remaining tail) _ 0 from ⟨EvalsToInTime.refl step _⟩)
  | succ n ih =>
    have h := thenRun (one (corner_bit d seen (n + remaining) (List.replicate n true ++ tail))) (ih (seen + 1))
    simpa only [List.replicate_succ, List.cons_append, Nat.succ_add, Nat.add_comm 1 n, Nat.add_assoc] using! h

private theorem read_tiles {bits rest : List Bool} {d : Nat} (h : readUnary bits = some (d, rest)) :
    RunsIn (scanTiles 0 bits) (scanCorner d 0 d rest) (d + 1) := by
  have first := tiles_prefix d 0 (false :: rest)
  rw [Nat.zero_add] at first
  have all := thenRun first (one (tile_end d rest))
  rw [ThresholdEncoding.readUnary_prefix h]
  simpa only [unary, List.append_assoc, List.singleton_append] using! all

private theorem read_corner {bits rest : List Bool} {d corner : Nat}
    (h : readUnary bits = some (corner, rest)) (fits : corner < d) :
    RunsIn (scanCorner d 0 d bits)
      (tableImage (cornerWork corner (d - corner)) (RankHeaderTM.tablesStart d rest)) (corner + 1) := by
  let left := d - corner - 1
  have width : corner + (left + 1) = d := by omega
  have rem : left + 1 = d - corner := by omega
  have first := corners_prefix d corner 0 (left + 1) (false :: rest)
  rw [width, Nat.zero_add] at first
  have all := thenRun first (one (corner_end d corner left rest))
  rw [rem] at all
  rw [ThresholdEncoding.readUnary_prefix h]
  simpa only [unary, List.append_assoc, List.singleton_append] using! all

private theorem corner_overflow (d : Nat) (tail : List Bool) :
    ∃ c, RunsIn (scanCorner d 0 d (List.replicate d true ++ tail)) c (d + 1) ∧
      step c = none ∧ result c = none := by
  have first := corners_prefix d d 0 0 tail
  rw [Nat.add_zero, Nat.zero_add] at first
  exact ⟨_, thenRun first (one (corner_exhausted d d tail)), rfl, rfl⟩

private theorem corner_bad {bits : List Bool} (d : Nat)
    (bad : ∀ n rest, readUnary bits = some (n, rest) → d ≤ n) :
    ∃ c, RunsIn (scanCorner d 0 d bits) c (bits.length + 1) ∧ step c = none ∧ result c = none := by
  cases h : readUnary bits with
  | some fields =>
    obtain ⟨n, tail⟩ := fields
    have hnd := bad n tail h
    have len := ThresholdEncoding.readUnary_length h
    have split : List.replicate n true = List.replicate d true ++ List.replicate (n - d) true := by
      rw [List.replicate_append_replicate, Nat.add_sub_of_le hnd]
    obtain ⟨c, run, stop, no⟩ := corner_overflow d (List.replicate (n - d) true ++ false :: tail)
    rw [← List.append_assoc, ← split] at run
    rw [ThresholdEncoding.readUnary_prefix h]
    have bound : d + 1 ≤ (unary n ++ tail).length + 1 := by
      simp only [List.length_append, ThresholdEncoding.unary_length]
      omega
    refine ⟨c, widen ?_ bound, stop, no⟩
    simpa only [unary, List.append_assoc, List.singleton_append] using! run
  | none =>
    have all := RankHeaderTM.no_delimiter h
    by_cases len : bits.length < d
    · let left := d - bits.length
      have count : bits.length + left = d := by omega
      have first := corners_prefix d bits.length 0 left []
      rw [count, Nat.zero_add, List.append_nil, ← all] at first
      exact ⟨_, thenRun first (one (corner_empty d bits.length left)), rfl, rfl⟩
    · have fits : d ≤ bits.length := by omega
      have split : List.replicate d true ++ List.replicate (bits.length - d) true = bits := by
        rw [List.replicate_append_replicate, Nat.add_sub_of_le fits, ← all]
      obtain ⟨c, run, stop, no⟩ := corner_overflow d (List.replicate (bits.length - d) true)
      rw [split] at run
      exact ⟨c, widen run (by omega), stop, no⟩

theorem read_refines (bits : List Bool) : (read bits).bind Fields.toInput = readTilingInput bits := by
  unfold read readTilingInput
  cases hd : readUnary bits with
  | none => rfl
  | some fields =>
    obtain ⟨d, rest⟩ := fields
    cases hc : readUnary rest with
    | none => simp [hc]
    | some cornerFields =>
      obtain ⟨c, rows⟩ := cornerFields
      by_cases ok : c < d ∧ 2 * (d * d) ≤ rows.length
      · have first : ThresholdEncoding.readTable (rows.take (2 * (d * d))) =
            (ThresholdEncoding.readTable rows : Fin d → Fin d → Bool) := by
          funext i j
          have bound := (finProdFinEquiv (i, j)).isLt
          simp only [ThresholdEncoding.readTable, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt
            (show (finProdFinEquiv (i, j)).val < 2 * (d * d) by omega)]
        have second : ThresholdEncoding.readTable ((rows.take (2 * (d * d))).drop (d * d)) =
            (ThresholdEncoding.readTable (rows.drop (d * d)) : Fin d → Fin d → Bool) := by
          funext i j
          have bound := (finProdFinEquiv (i, j)).isLt
          simp only [ThresholdEncoding.readTable, List.getD_eq_getElem?_getD, List.getElem?_drop,
            List.getElem?_take_of_lt (show d * d + (finProdFinEquiv (i, j)).val < 2 * (d * d) by omega)]
        simp [hc, ok, Fields.toInput, first, second]
      · simp [hc, ok]

private theorem initial (bits : List Bool) : initList machine bits = scanTiles 0 bits := by
  unfold initList scanTiles ready config
  congr 1
  funext k
  cases k with | header k => cases k <;> rfl | _ => rfl

/-- Decode the source of the succinct reduction, preserving the raw rule
tables and size field. A malformed input halts with no result as well. -/
theorem run_input (bits : List Bool) :
    ∃ c, Nonempty (EvalsToInTime machine.step (initList machine bits) (some c) (timeBound bits.length)) ∧
      machine.step c = none ∧ result c = read bits ∧ ∀ f, read bits = some f → c = final f := by
  rw [initial]
  change ∃ c, RunsIn _ c _ ∧ step c = none ∧ _
  cases hd : readUnary bits with
  | none =>
    have all := RankHeaderTM.no_delimiter hd
    have first := tiles_prefix bits.length 0 []
    rw [Nat.zero_add, List.append_nil, ← all] at first
    refine ⟨_, widen (thenRun first (one (tile_reject bits.length))) (by unfold timeBound; omega), rfl, ?_, ?_⟩
    · simp [result, rejectedAt, clear, read, hd]
    · intro f ok
      simp [read, hd] at ok
  | some fields =>
    obtain ⟨d, rest⟩ := fields
    have len₁ := ThresholdEncoding.readUnary_length hd
    have first := read_tiles hd
    by_cases existsCorner : ∃ c tail, readUnary rest = some (c, tail) ∧ c < d
    · obtain ⟨corner, tail, hc, fits⟩ := existsCorner
      have len₂ := ThresholdEncoding.readUnary_length hc
      have second := read_corner hc fits
      let work := cornerWork corner (d - corner)
      obtain ⟨stop, tables, halted, parsed, shape⟩ := RankHeaderTM.read_tables_tm d tail
      have third := map_timed_run (tableImage work) (fun _ _ => table_step work) tables
      have run := thenRun first (thenRun second (thenRun third (one (stop_tables work halted))))
      refine ⟨tableFinal work stop, widen run (by unfold timeBound; omega), rfl, ?_, ?_⟩
      · refine (result_tables work stop).trans ?_
        rw [parsed]
        by_cases room : 2 * (d * d) ≤ tail.length
        · simp [RankHeaderTM.readTables, read, hd, hc, room, fits, work, cornerWork, List.length_replicate]
        · simp [RankHeaderTM.readTables, read, hd, hc, room]
      · intro f ok
        by_cases room : 2 * (d * d) ≤ tail.length
        · simp only [read, hd, hc, bind, Option.bind_some, fits, room, and_self, ite_true,
            Option.some.injEq] at ok
          subst f
          have stop_eq := shape ⟨d, tail.take (2 * (d * d)), tail.drop (2 * (d * d))⟩
            (by simp [RankHeaderTM.readTables, room])
          exact congrArg (tableFinal work) stop_eq
        · simp [read, hd, hc, room] at ok
    · have bad c tail (h : readUnary rest = some (c, tail)) : d ≤ c := by
        by_contra! fits
        exact existsCorner ⟨c, tail, h, fits⟩
      obtain ⟨stop, run, halt, no⟩ := corner_bad d bad
      have invalid : read bits = none := by
        cases hc : readUnary rest with
        | none => simp [read, hd, hc]
        | some fields =>
          obtain ⟨c, tail⟩ := fields
          have fits : ¬ c < d := by have hn := bad c tail hc; omega
          simp [read, hd, hc, fits]
      refine ⟨stop, widen (thenRun first run) (by unfold timeBound; omega), halt, no.trans invalid.symm, ?_⟩
      intro f ok
      simp [invalid] at ok

end NPOracle.GridTiling.TilingInputTM
