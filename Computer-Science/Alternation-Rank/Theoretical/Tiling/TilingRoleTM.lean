import Theoretical.Tiling.TilingRoleTMModel
import Theoretical.Tiling.TilingSignWord
import Mathlib.Tactic.Linarith

namespace NPOracle.GridTiling.TilingRoleTM

open Turing StateTransition TilingSignWord

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (start finish : Cfg) (time : Nat) : Prop := Nonempty (EvalsToInTime step start (some finish) time)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {x y z : Cfg} {p q : Nat} (h : RunsIn x y p) (k : RunsIn y z q) :
    RunsIn x z (p + q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q x y (some z) h k⟩

private theorem widen {x y : Cfg} {p q : Nat} (h : RunsIn x y p) (hp : p ≤ q) : RunsIn x y q := by
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans hp⟩⟩

private def counted (s : Tapes) (tiles : Bool) (word : List Unit) : Tapes :=
  { s with counts := Function.update s.counts tiles word }

private def deposited (b : Block) (n : Nat) (s : Tapes) : Tapes :=
  match b.role with
  | some role => { s with reversed := List.replicate n role ++ s.reversed }
  | none => { s with rows := List.replicate n () ++ s.rows }

local macro "role_step" : tactic =>
  `(tactic| simp [step, ready, config, instructions, clear, jump, pop, counted, deposited,
    Block.role, Block.tiles, TM2.step, TM2.stepAux, Function.update] <;> congr <;>
    funext k <;> cases k with | count i => cases i <;> rfl | _ => rfl)

private theorem deposit_more (b : Block) (n : Nat) (s : Tapes) :
    deposited b n (deposited b 1 s) = deposited b (n + 1) s := by
  cases b <;> simp only [deposited, Block.role, List.replicate_add, List.append_assoc]

private theorem scan_bit (b : Block) (s : Tapes) (tail : List Unit) :
    step (ready (.scan b) (counted s b.tiles (() :: tail))) =
      some (ready (.scan b) (counted (deposited b 1 { s with scratch := () :: s.scratch }) b.tiles tail)) := by
  cases b <;> role_step

private theorem scan_end (b : Block) (s : Tapes) :
    step (ready (.scan b) (counted s b.tiles [])) = some (ready (.restore b) (counted s b.tiles [])) := by
  cases b <;> role_step

private theorem scan_counter (b : Block) (n : Nat) (s : Tapes) :
    RunsIn (ready (.scan b) (counted s b.tiles (List.replicate n ())))
      (ready (.restore b) (counted (deposited b n { s with scratch := List.replicate n () ++ s.scratch }) b.tiles []))
      (n + 1) := by
  induction n generalizing s with
  | zero =>
    cases b <;> simpa only [List.replicate_zero, List.nil_append, deposited, Block.role] using! one (scan_end _ s)
  | succ n ih =>
    have first := one (scan_bit b s (List.replicate n ()))
    have rest := ih (deposited b 1 { s with scratch := () :: s.scratch })
    have scratch : List.replicate n () ++ () :: s.scratch = List.replicate (n + 1) () ++ s.scratch := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    have commute :
        { deposited b 1 { s with scratch := () :: s.scratch } with scratch := List.replicate n () ++ () :: s.scratch } =
          deposited b 1 { s with scratch := List.replicate (n + 1) () ++ s.scratch } := by
      cases b <;> simp only [deposited, Block.role, scratch]
    have sc : (deposited b 1 { s with scratch := () :: s.scratch }).scratch = () :: s.scratch := by cases b <;> rfl
    rw [sc, commute, deposit_more] at rest
    simpa only [List.replicate_succ, Nat.add_comm 1 (n + 1)] using! thenRun first rest

private theorem restore_bit (b : Block) (s : Tapes) :
    step (ready (.restore b) { s with scratch := () :: s.scratch }) =
      some (ready (.restore b) (counted s b.tiles (() :: s.counts b.tiles))) := by
  cases b <;> role_step

private theorem restore_end (b : Block) (s : Tapes) :
    step (ready (.restore b) { s with scratch := [] }) = some (ready b.next { s with scratch := [] }) := by role_step

private theorem restore_counter (b : Block) (n : Nat) (s : Tapes) :
    RunsIn (ready (.restore b) { s with scratch := List.replicate n () })
      (ready b.next (counted { s with scratch := [] } b.tiles (List.replicate n () ++ s.counts b.tiles))) (n + 1) := by
  induction n generalizing s with
  | zero =>
    simpa only [List.replicate_zero, List.nil_append, counted, Function.update_eq_self] using! one (restore_end b s)
  | succ n ih =>
    have first := one (restore_bit b { s with scratch := List.replicate n () })
    have rest := ih (counted s b.tiles (() :: s.counts b.tiles))
    have eq : List.replicate n () ++ () :: s.counts b.tiles = List.replicate (n + 1) () ++ s.counts b.tiles := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    simpa only [counted, Function.update_self, Function.update_idem, eq, List.replicate_succ,
      Nat.add_comm 1 (n + 1)] using! thenRun first rest

private theorem run_block (b : Block) (n : Nat) (s : Tapes)
    (counter : s.counts b.tiles = List.replicate n ()) (scratch : s.scratch = []) :
    RunsIn (ready (.scan b) s) (ready b.next (deposited b n s)) (2 * (n + 1)) := by
  have scan := scan_counter b n s
  have restore := restore_counter b n (counted (deposited b n s) b.tiles [])
  have front : counted s b.tiles (List.replicate n ()) = s := by
    simp [counted, ← counter, Function.update_eq_self]
  rw [front] at scan
  have align : deposited b n { s with scratch := List.replicate n () ++ s.scratch } =
      { deposited b n s with scratch := List.replicate n () } := by
    cases b <;> simp [deposited, Block.role, scratch]
  rw [align] at scan
  have back : counted { counted (deposited b n s) b.tiles [] with scratch := [] } b.tiles
      (List.replicate n () ++ (counted (deposited b n s) b.tiles []).counts b.tiles) = deposited b n s := by
    cases b <;> simp_all [counted, Block.role, Block.tiles, deposited, Function.update_idem]
  rw [back] at restore
  simpa only [Nat.two_mul] using! thenRun scan restore

private theorem phase_step (s : Tapes) :
    step (ready .phase s) = some (ready (.markKey (false, false))
      { s with reversed := .realMark :: .phase :: s.reversed }) := by role_step

private theorem mark_step (m : Matching) (s : Tapes) :
    step (ready (.markKey m) s) = some (ready (.scan (.key m false))
      { s with reversed := .key m :: s.reversed }) := by role_step

private theorem row_bit (m : Matching) (s : Tapes) :
    step (ready (.row m) { s with rows := () :: s.rows }) =
      some (ready (.scan (.pairCheck m)) s) := by role_step

private def afterPair (m : Matching) : Label :=
  (nextMatch m).elim .finish (fun group => .scan (.countRows group))

private theorem row_end (m : Matching) (s : Tapes) :
    step (ready (.row m) { s with rows := [] }) = some (ready (afterPair m) { s with rows := [] }) := by
  unfold afterPair
  role_step

private theorem run_key (m : Matching) (w d : Nat) (acc : List Role) :
    RunsIn (ready (.markKey m) { base w d with reversed := acc })
      (ready ((Block.key m true).next) { base w d with
        reversed := List.replicate (1 + (w + w)) (.key m) ++ acc }) (1 + (2 * (w + 1) + 2 * (w + 1))) := by
  have start := one (mark_step m { base w d with reversed := acc })
  have f := run_block (.key m false) w { base w d with reversed := .key m :: acc } rfl rfl
  have g := run_block (.key m true) w
    { base w d with reversed := List.replicate w (.key m) ++ .key m :: acc } rfl rfl
  have form : List.replicate w (.key m) ++ (List.replicate w (.key m) ++ .key m :: acc) =
      List.replicate (1 + (w + w)) (.key m) ++ acc := by
    rw [Nat.add_comm 1, List.replicate_add, List.replicate_add]
    simp only [List.append_assoc]
    rfl
  dsimp only [deposited, Block.role, Block.next] at f g ⊢
  simpa only [form] using! thenRun start (thenRun f g)

private theorem run_rows (m : Matching) (w d count : Nat) (acc : List Role) :
    RunsIn (ready (.row m) { base w d with rows := List.replicate count (), reversed := acc })
      (ready (afterPair m) { base w d with reversed := List.replicate (count * d) (.pairCheck m) ++ acc })
      (count * (1 + 2 * (d + 1)) + 1) := by
  induction count generalizing acc with
  | zero =>
    simpa only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.nil_append] using!
      one (row_end m { base w d with reversed := acc })
  | succ count ih =>
    let frame := { base w d with rows := List.replicate count (), reversed := acc }
    have first := one (row_bit m frame)
    have block := run_block (.pairCheck m) d frame rfl rfl
    have rest := ih (List.replicate d (.pairCheck m) ++ acc)
    dsimp only [frame, deposited, Block.role, Block.next] at first block
    have all := thenRun first (thenRun block rest)
    have length : count * d + d = (count + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
    have clock : 1 + (2 * (d + 1) + (count * (1 + 2 * (d + 1)) + 1)) = (count + 1) * (1 + 2 * (d + 1)) + 1 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    simpa only [List.replicate_succ, ← List.append_assoc, List.replicate_append_replicate, length, clock] using! all

private theorem run_pair (m : Matching) (w d : Nat) (acc : List Role) :
    RunsIn (ready (.scan (.countRows m)) { base w d with reversed := acc })
      (ready (afterPair m) { base w d with reversed := List.replicate (d * d) (.pairCheck m) ++ acc })
      (2 * (d + 1) + (d * (1 + 2 * (d + 1)) + 1)) := by
  have copy := run_block (.countRows m) d { base w d with reversed := acc } rfl rfl
  have beginRows : RunsIn (ready (.scan (.countRows m)) { base w d with reversed := acc })
      (ready (.row m) { base w d with rows := List.replicate d (), reversed := acc }) (2 * (d + 1)) := by
    simpa only [deposited, Block.role, Block.next, base, List.append_nil] using! copy
  exact thenRun beginRows (run_rows m w d d acc)

private theorem finish_bit (b : Role) (s : Tapes) :
    step (ready .finish { s with reversed := b :: s.reversed }) =
      some (ready .finish { s with output := b :: s.output, queries := () :: s.queries }) := by role_step

private theorem finish_end (s : Tapes) :
    step (ready .finish { s with reversed := [] }) = some (config none clear { s with reversed := [] }) := by role_step

private theorem reverse_roles (word : List Role) (s : Tapes) :
    RunsIn (ready .finish { s with reversed := word })
      (config none clear { s with
        reversed := [], output := word.reverse ++ s.output, queries := List.replicate word.length () ++ s.queries })
      (word.length + 1) := by
  induction word generalizing s with
  | nil => exact one (finish_end s)
  | cons b word ih =>
    have count : List.replicate word.length () ++ () :: s.queries =
        List.replicate (word.length + 1) () ++ s.queries := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    have run := thenRun (one (finish_bit b { s with reversed := word }))
      (ih { s with output := b :: s.output, queries := () :: s.queries })
    simpa only [List.reverse_cons, List.length_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (word.length + 1), count] using! run

private theorem run_keys (w d : Nat) (acc : List Role) :
    RunsIn (ready (.markKey (false, false)) { base w d with reversed := acc })
      (ready (.scan .uniqueCheck) { base w d with reversed := (repeatedMatches .key (1 + (w + w))).reverse ++ acc })
      (4 * (1 + (2 * (w + 1) + 2 * (w + 1)))) := by
  let block (m : Matching) := List.replicate (1 + (w + w)) (Role.key m)
  have k00 := run_key (false, false) w d acc
  have k01 := run_key (false, true) w d (block (false, false) ++ acc)
  have k10 := run_key (true, false) w d (block (false, true) ++ (block (false, false) ++ acc))
  have k11 := run_key (true, true) w d (block (true, false) ++ (block (false, true) ++ (block (false, false) ++ acc)))
  simp only [Block.next, nextMatch, Option.elim_some, Option.elim_none] at k00 k01 k10 k11
  let perKey := 1 + (2 * (w + 1) + 2 * (w + 1))
  have clock : perKey + (perKey + (perKey + perKey)) = 4 * perKey := by omega
  simpa only [repeatedMatches, matchingOrder, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.reverse_append, List.reverse_replicate, List.append_assoc, ← clock, perKey, block] using!
      thenRun k00 (thenRun k01 (thenRun k10 k11))

private theorem run_all_pairs (w d : Nat) (acc : List Role) :
    RunsIn (ready (.scan (.countRows (false, false))) { base w d with reversed := acc })
      (ready .finish { base w d with reversed := (repeatedMatches .pairCheck (d * d)).reverse ++ acc })
      (4 * (2 * (d + 1) + (d * (1 + 2 * (d + 1)) + 1))) := by
  let block (m : Matching) := List.replicate (d * d) (Role.pairCheck m)
  have p00 := run_pair (false, false) w d acc
  have p01 := run_pair (false, true) w d (block (false, false) ++ acc)
  have p10 := run_pair (true, false) w d (block (false, true) ++ (block (false, false) ++ acc))
  have p11 := run_pair (true, true) w d (block (true, false) ++ (block (false, true) ++ (block (false, false) ++ acc)))
  simp only [afterPair, nextMatch, Option.elim_some, Option.elim_none] at p00 p01 p10 p11
  let perPair := 2 * (d + 1) + (d * (1 + 2 * (d + 1)) + 1)
  have clock : perPair + (perPair + (perPair + perPair)) = 4 * perPair := by omega
  simpa only [repeatedMatches, matchingOrder, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.reverse_append, List.reverse_replicate, List.append_assoc, ← clock, perPair, block] using!
      thenRun p00 (thenRun p01 (thenRun p10 p11))

/-- Build the writer's role input and unary query count from the two unary
width counters in the input and arithmetic stages. -/
theorem run_roles (w d : Nat) :
    Nonempty (EvalsToInTime machine.step (start w d) (some (final w d)) (timeBound w d)) ∧
      machine.step (final w d) = none ∧
      (final w d).stk .output = roles w d ∧ (final w d).stk .queries = List.replicate (queryCount w d) () := by
  let addresses := List.replicate (w + w) Role.address
  let features := repeatedMatches .key (1 + (w + w))
  let checks := repeatedMatches .pairCheck (d * d)
  let afterPhase := Role.realMark :: Role.phase :: addresses
  let afterFeatures := features.reverse ++ afterPhase
  let afterUnique := List.replicate d Role.uniqueCheck ++ afterFeatures
  have first := run_block (.clock false) w (base w d) rfl rfl
  have second := run_block (.clock true) w { base w d with reversed := List.replicate w .address } rfl rfl
  simp only [deposited, Block.role, Block.next, base, List.append_nil, List.replicate_append_replicate] at first second
  have endClock : RunsIn (start w d) (ready .phase { base w d with reversed := addresses })
      (2 * (w + 1) + 2 * (w + 1)) := thenRun first second
  have phase := one (phase_step { base w d with reversed := addresses })
  have keys := run_keys w d afterPhase
  have unique := run_block .uniqueCheck d { base w d with reversed := afterFeatures } rfl rfl
  simp only [deposited, Block.role, Block.next] at unique
  have pairs := run_all_pairs w d afterUnique
  have emissions : (roleBlocks w d).reverse = checks.reverse ++ afterUnique := by
    simp only [roleBlocks, checks, afterUnique, afterFeatures, afterPhase, features, addresses,
      List.reverse_append, List.reverse_replicate, List.append_assoc, List.reverse_cons, List.nil_append, List.cons_append]
  have run := thenRun endClock (thenRun phase (thenRun keys (thenRun unique pairs)))
  have forward : RunsIn (ready .finish { base w d with reversed := checks.reverse ++ afterUnique }) (final w d)
      ((roleBlocks w d).length + 1) := by
    have reverses := reverse_roles (roleBlocks w d).reverse (base w d)
    simp only [base, List.length_reverse, List.reverse_reverse, List.append_nil] at reverses
    simpa only [final, base, emissions] using! reverses
  have total := thenRun run forward
  have length : (roleBlocks w d).length = queryCount w d := by rw [← roles_eq_blocks]; exact List.length_ofFn
  refine ⟨widen total ?_, rfl, (roles_eq_blocks w d).symm, ?_⟩
  · rw [length, query_count]
    unfold timeBound
    nlinarith only [Nat.zero_le (w ^ 2), Nat.zero_le (d ^ 2), Nat.zero_le (w * d)]
  · change List.replicate (roleBlocks w d).length () = _
    rw [length]

end NPOracle.GridTiling.TilingRoleTM
