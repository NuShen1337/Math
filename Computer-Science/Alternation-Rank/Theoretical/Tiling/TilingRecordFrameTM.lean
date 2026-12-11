import Theoretical.Tiling.TilingRecordFrameTMModel

namespace NPOracle.GridTiling.TilingRecordFrameTM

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

private def emitted (s : Tapes) (bits : List Bool) : Tapes :=
  { s with reversed := bits.reverse ++ s.reversed }

private def Block.target : Block → Label
  | .legal => .count .separator
  | .features => .count .checks
  | .checks => .next

private def Block.bridge : Block → List Bool
  | .legal => separatorHeader
  | .features => TilingComparisonTM.andHeader
  | .checks => []

private def Count.target : Count → Label
  | .separator => .count .features
  | .features => .stream .features
  | .checks => .stream .checks
  | .tiles => .next

private def Count.bridge : Count → List Bool
  | .separator => featureHeader
  | _ => []

private def withCounter (s : Tapes) (c : Count) (n : List Unit) : Tapes :=
  { s with counter := Function.update s.counter c n }

local macro "frame_step" : tactic =>
  `(tactic| simp [step, ready, config, instructions, emit, jump, markBlock, Block.next, Block.target,
    Block.bridge, Count.next, Count.target, Count.bridge, readUnit, emitted, withCounter,
    separatorHeader, featureHeader, TilingComparisonTM.pairHeader, TilingComparisonTM.andHeader,
    TilingComparisonTM.orHeader, TilingLegalTM.negTag, unary, List.replicate_succ, TM2.step, TM2.stepAux,
    Function.update] <;> funext k <;> cases k with
    | counter c => cases c <;> rfl
    | _ => rfl)

private theorem stream_bit (b : Block) (s : Tapes) (bit : Bool) (xs : List (Option Bool)) :
    step (ready (.stream b) { s with pending := some bit :: xs }) =
      some (ready (.stream b) { s with pending := xs, reversed := bit :: s.reversed }) := by frame_step

private theorem stream_end (b : Block) (s : Tapes) :
    step (ready (.stream b) { s with pending := none :: s.pending }) =
      some (ready b.target (emitted s b.bridge)) := by cases b <;> frame_step

private theorem stream_run (b : Block) (s : Tapes) (bits : List Bool) :
    RunsIn (ready (.stream b) { s with pending := markBlock bits ++ s.pending })
      (ready b.target (emitted s (bits ++ b.bridge))) (bits.length + 1) := by
  induction bits generalizing s with
  | nil => exact one (stream_end b s)
  | cons bit bits ih =>
    have h := thenRun (one (stream_bit b s bit (markBlock bits ++ s.pending)))
      (ih { s with reversed := bit :: s.reversed })
    simpa only [markBlock, emitted, List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.nil_append, List.length_cons, Nat.add_comm 1 (bits.length + 1)] using h

private theorem count_unit (s : Tapes) (c : Count) (n : Nat) :
    step (ready (.count c) (withCounter s c (List.replicate (n+1) ()))) =
      some (ready (.count c) (withCounter { s with saved := () :: s.saved, reversed := true :: s.reversed }
        c (List.replicate n ()))) := by cases c <;> frame_step

private theorem count_end (s : Tapes) (c : Count) :
    step (ready (.count c) (withCounter s c [])) =
      some (ready (.restore c) (withCounter { s with reversed := false :: s.reversed } c [])) := by
  cases c <;> frame_step

private theorem count_run (s : Tapes) (c : Count) (n : Nat) :
    RunsIn (ready (.count c) (withCounter s c (List.replicate n ())))
      (ready (.restore c) (withCounter (emitted { s with saved := List.replicate n () ++ s.saved } (unary n)) c []))
      (n+1) := by
  induction n generalizing s with
  | zero => exact one (count_end s c)
  | succ n ih =>
    have h := thenRun (one (count_unit s c n)) (ih { s with saved := () :: s.saved, reversed := true :: s.reversed })
    have u : unary (n + 1) = true :: unary n := by simp [unary, List.replicate_succ]
    simpa only [u, emitted, List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append,
      List.replicate_succ', Nat.add_comm 1 (n + 1)] using h

private theorem restore_unit (s : Tapes) (c : Count) (n : Nat) :
    step (ready (.restore c) { s with saved := List.replicate (n + 1) () }) =
      some (ready (.restore c) (withCounter { s with saved := List.replicate n () } c (() :: s.counter c))) := by
  cases c <;> frame_step

private theorem restore_end (s : Tapes) (c : Count) :
    step (ready (.restore c) { s with saved := [] }) =
      some (ready c.target (emitted { s with saved := [] } c.bridge)) := by cases c <;> frame_step

private theorem restore_run (s : Tapes) (c : Count) (n : Nat) :
    RunsIn (ready (.restore c) { s with saved := List.replicate n () })
      (ready c.target (emitted (withCounter { s with saved := [] } c (List.replicate n () ++ s.counter c)) c.bridge))
      (n + 1) := by
  induction n generalizing s with
  | zero => simpa [withCounter] using one (restore_end s c)
  | succ n ih =>
    have h := thenRun (one (restore_unit s c n)) (ih (withCounter s c (() :: s.counter c)))
    simpa only [withCounter, Function.update_self, Function.update_idem, List.replicate_succ',
      List.append_assoc, List.singleton_append, List.nil_append, Nat.add_comm 1 (n + 1)] using h

private theorem counter_run (s : Tapes) (c : Count) (n : Nat)
    (h : s.counter c = List.replicate n ()) (hs : s.saved = []) :
    RunsIn (ready (.count c) s) (ready c.target (emitted s (unary n ++ c.bridge))) (2 * (n + 1)) := by
  have a := count_run s c n
  have b := restore_run (withCounter (emitted s (unary n)) c []) c n
  simp only [withCounter, emitted, hs, Function.update_self, Function.update_idem, List.append_nil] at a b
  rw [← h] at a b
  simp only [Function.update_eq_self] at a b
  cases s
  simp_all only [emitted, List.reverse_append, List.append_assoc]
  rw [two_mul]
  exact thenRun a b

private theorem next_row (s : Tapes) (r : Row) (pending : List (Option Bool)) :
    step (ready .next { s with pending := r.marked ++ pending }) =
      some (ready (.stream .legal) (emitted { s with pending := r.marked ++ pending } TilingComparisonTM.pairHeader)) := by
  rcases r with ⟨legal, features, checks⟩
  cases legal <;> unfold Row.marked <;> frame_step

private theorem no_row (s : Tapes) :
    step (ready .next { s with pending := [] }) = some (ready .finish { s with pending := [] }) := by frame_step

private theorem row_run (s : Tapes) (r : Row) (sep f c : Nat) (hs : s.saved = [])
    (a : s.counter .separator = List.replicate sep ()) (b : s.counter .features = List.replicate f ())
    (d : s.counter .checks = List.replicate c ()) :
    RunsIn (ready .next { s with pending := r.marked ++ s.pending })
      (ready .next (emitted s (r.frame sep f c))) (3 * (r.frame sep f c).length) := by
  let tail₁ := markBlock r.features ++ (markBlock r.checks ++ s.pending)
  let tail₂ := markBlock r.checks ++ s.pending
  let s₀ := emitted { s with pending := tail₁ } TilingComparisonTM.pairHeader
  let s₁ := emitted s₀ (r.legal ++ separatorHeader)
  let s₂ := emitted s₁ (unary sep ++ featureHeader)
  let s₃ := emitted s₂ (unary f)
  let s₄ := emitted { s₃ with pending := tail₂ } (r.features ++ TilingComparisonTM.andHeader)
  let s₅ := emitted s₄ (unary c)
  have p := one (next_row s r s.pending)
  have q := stream_run .legal s₀ r.legal
  have j := counter_run s₁ .separator sep a hs
  have k := counter_run s₂ .features f b hs
  have l := stream_run .features { s₃ with pending := tail₂ } r.features
  have m := counter_run s₄ .checks c d hs
  have n := stream_run .checks { s₅ with pending := s.pending } r.checks
  simp only [Count.bridge, List.append_nil] at k m
  have startEq : ready (.stream .legal) (emitted { s with pending := r.marked ++ s.pending }
      TilingComparisonTM.pairHeader) = ready (.stream .legal) { s₀ with pending := markBlock r.legal ++ s₀.pending } := by
    simp [s₀, tail₁, Row.marked, emitted, List.append_assoc]
  rw [startEq] at p
  have h := thenRun p (thenRun q (thenRun j (thenRun k (thenRun l (thenRun m n)))))
  have last : ready Block.checks.target (emitted { s₅ with pending := s.pending } (r.checks ++ Block.checks.bridge)) =
      ready .next (emitted s (r.frame sep f c)) := by
    simp [s₅, s₄, s₃, s₂, s₁, s₀, Row.frame, Block.bridge, Block.target, emitted, List.append_assoc]
  rw [last] at h
  refine widen h ?_
  simp [Row.frame, separatorHeader, featureHeader, TilingComparisonTM.pairHeader, TilingComparisonTM.andHeader,
    TilingLegalTM.negTag, unary]
  omega

private theorem rows_run (s : Tapes) (rows : List Row) (sep f c : Nat) (hs : s.saved = [])
    (a : s.counter .separator = List.replicate sep ()) (b : s.counter .features = List.replicate f ())
    (d : s.counter .checks = List.replicate c ()) :
    RunsIn (ready .next { s with pending := rows.flatMap Row.marked })
      (ready .finish (emitted { s with pending := [] } (rows.flatMap (Row.frame sep f c))))
      (3 * (rows.flatMap (Row.frame sep f c)).length + 1) := by
  induction rows generalizing s with
  | nil => exact one (no_row s)
  | cons r rows ih =>
    let prepared := { s with pending := rows.flatMap Row.marked }
    have first := row_run prepared r sep f c hs a b d
    have rest := ih (emitted prepared (r.frame sep f c)) hs a b d
    have h := thenRun first rest
    have time : 3 * (r.frame sep f c).length + (3 * (rows.flatMap (Row.frame sep f c)).length + 1) =
        3 * ((r.frame sep f c).length + (rows.flatMap (Row.frame sep f c)).length) + 1 := by omega
    rw [time] at h
    simpa only [prepared, List.flatMap_cons, List.length_append, emitted, List.reverse_append,
      List.append_assoc] using h

private theorem finish_bit (s : Tapes) (bit : Bool) (xs out : List Bool) :
    step (ready .finish { s with reversed := bit :: xs, output := out }) =
      some (ready .finish { s with reversed := xs, output := bit :: out }) := by frame_step

private theorem finish_end (s : Tapes) :
    step (ready .finish { s with reversed := [] }) = some (config none { s with reversed := [] }) := by frame_step

private theorem finish_run (s : Tapes) (xs out : List Bool) :
    RunsIn (ready .finish { s with reversed := xs, output := out })
      (config none { s with reversed := [], output := xs.reverse ++ out }) (xs.length + 1) := by
  induction xs generalizing out with
  | nil => exact one (finish_end { s with output := out })
  | cons b xs ih =>
    have h := thenRun (one (finish_bit s b xs out)) (ih (b :: out))
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (xs.length + 1)] using h

/-- A finite machine writes all disjunction and conjunction frames around
the row payloads. The number of ticks is linear in the final stream length. -/
theorem run_frames (sep f c : Nat) (rows : List Row) :
    Nonempty (EvalsToInTime machine.step (start sep f c rows) (some (final sep f c rows))
      (timeBound sep f c rows)) ∧ machine.step (final sep f c rows) = none := by
  let s : Tapes := { counter := counters sep f c rows.length }
  let input := { s with pending := rows.flatMap Row.marked }
  let s₀ := emitted input TilingComparisonTM.orHeader
  let s₁ := emitted s₀ (unary rows.length)
  have a : step (start sep f c rows) = some (ready (.count .tiles) s₀) := by
    unfold start s₀ input s
    frame_step
  have b := counter_run s₀ .tiles rows.length rfl rfl
  simp only [Count.bridge, List.append_nil] at b
  have c₁ := rows_run s₁ rows sep f c rfl rfl rfl rfl
  have h := thenRun (one a) (thenRun b c₁)
  have eq : ready .finish (emitted { s₁ with pending := [] } (rows.flatMap (Row.frame sep f c))) =
      ready .finish { s with reversed := (packed sep f c rows).reverse } := by
    simp [s₁, s₀, s, input, packed, emitted, List.append_assoc]
  rw [eq] at h
  have out := finish_run s (packed sep f c rows).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at out
  refine ⟨widen (thenRun h out) ?_, rfl⟩
  unfold timeBound
  simp [packed, TilingComparisonTM.orHeader, unary]
  omega

theorem packed_eq_formula {w d : Nat} (T : Instance w d) :
    packed (w+w) (Fintype.card (Feature w)) (Fintype.card (Check d)) (formulaRows T) =
      TilingFormulaEncoding.formula T := by
  have payload : (List.finRange d).flatMap (fun tile =>
      Row.frame (w+w) (Fintype.card (Feature w)) (Fintype.card (Check d))
        ⟨TilingFormulaEncoding.legal T tile,
          (List.finRange (Fintype.card (Feature w))).flatMap (TilingFormulaEncoding.featureTests T),
          (List.finRange (Fintype.card (Check d))).flatMap (TilingFormulaEncoding.checkTests T tile)⟩) =
      (List.finRange d).flatMap fun tile => TilingFormulaEncoding.both (TilingFormulaEncoding.legal T tile)
        (TilingFormulaEncoding.record T tile) := by
    apply List.flatMap_congr
    intro tile _
    simp [Row.frame, TilingFormulaEncoding.record, TilingFormulaEncoding.both, TilingFormulaEncoding.all,
      TilingFormulaEncoding.neg, TilingFormulaEncoding.wire, FormulaWireBlockTM.atomBits, separatorHeader,
      featureHeader, TilingLegalTM.negTag, TilingComparisonTM.pairHeader, TilingComparisonTM.andHeader,
      List.finRange_succ, List.append_assoc]
  simp only [packed, formulaRows, List.length_map, List.length_finRange, List.flatMap_map, payload,
    TilingFormulaEncoding.formula, TilingFormulaEncoding.any, TilingComparisonTM.orHeader]

/-- Assemble the original reduction formula from the prepared row blocks,
including its separator wire and every conjunction arity. -/
theorem run_formula_frames {w d : Nat} (T : Instance w d) :
    ∃ last, Nonempty (EvalsToInTime machine.step
        (start (w+w) (Fintype.card (Feature w)) (Fintype.card (Check d)) (formulaRows T))
        (some last) (8 * ((TilingFormulaEncoding.formula T).length + 1))) ∧
      machine.step last = none ∧ last.stk .output = TilingFormulaEncoding.formula T := by
  obtain ⟨run, stopped⟩ := run_frames (w+w) (Fintype.card (Feature w)) (Fintype.card (Check d)) (formulaRows T)
  unfold timeBound at run
  rw [packed_eq_formula] at run
  exact ⟨_, run, stopped, packed_eq_formula T⟩

end NPOracle.GridTiling.TilingRecordFrameTM
