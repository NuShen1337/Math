import Theoretical.Rank.RankSignRowTMModel
import Theoretical.Rank.RankCoordinateTM
import Theoretical.Rank.RankHeaderTM
import Theoretical.Rank.RankRowsTM

namespace NPOracle.RankSignRowTM

open Turing StateTransition

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (a b : Cfg) (bound : Nat) : Prop := Nonempty (EvalsToInTime step a (some b) bound)

private theorem one {a b : Cfg} (h : step a = some b) : RunsIn a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {a b c : Cfg} {p q : Nat} (h : RunsIn a b p) (k : RunsIn b c q) : RunsIn a c (p + q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step p q a b (some c) h k⟩

private theorem widen {a b : Cfg} {p q : Nat} (h : RunsIn a b p) (hp : p ≤ q) : RunsIn a b q := by
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans hp⟩⟩

private def coordinateImage (okay : Bool) (s : Stacks) (c : RankCoordinateTM.Cfg) : Cfg :=
  config (some (c.l.elim .afterCoordinate Label.coordinate)) { status okay with coordinate := c.var } s c.stk

private theorem coordinate_update (s : Stacks) (p : ∀ k, List (RankCoordinateTM.Alphabet k))
    (k : RankCoordinateTM.Stack) (w : List (RankCoordinateTM.Alphabet k)) :
    Function.update (stores s p) (.coordinate k) w = stores s (Function.update p k w) := by
  funext j
  cases j with
  | coordinate j =>
    by_cases h : j = k
    · subst j; simp [stores]
    · have ne : Stack.coordinate j ≠ .coordinate k := fun e => h (Stack.coordinate.inj e)
      simp [stores, Function.update_of_ne ne, Function.update_of_ne h]
  | part past => cases past <;> simp [stores, Function.update]
  | positive | negative | scratch => simp [stores, Function.update]

private theorem coordinate_aux (ok : Bool) (s : Stacks) (q : RankCoordinateTM.Code)
    (r : RankCoordinateTM.Register) (p : ∀ k, List (RankCoordinateTM.Alphabet k)) :
    TM2.stepAux (liftCoordinate q) { status ok with coordinate := r } (stores s p) =
      coordinateImage ok s (TM2.stepAux q r p) := by
  induction q generalizing r p with
  | push k f q ih =>
    simp only [liftCoordinate, TM2.stepAux]
    exact (congrArg (TM2.stepAux (liftCoordinate q) _) (coordinate_update s p k (f r :: p k))).trans (ih _ _)
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simp only [liftCoordinate, TM2.stepAux]
    exact (congrArg (TM2.stepAux (liftCoordinate q) _) (coordinate_update s p k (p k).tail)).trans (ih _ _)
  | load f q ih => exact ih _ _
  | branch f p q hp hq => cases hf : f r <;> simp [liftCoordinate, TM2.stepAux, hf, hp, hq]
  | goto f => rfl
  | halt => rfl

private theorem coordinate_step_lift (ok : Bool) (s : Stacks) (positive negative : Bool) {a b : RankCoordinateTM.Cfg}
    (h : (RankCoordinateTM.machine positive negative).step a = some b) :
    step (coordinateImage ok s a) = some (coordinateImage ok s b) := by
  cases a with
  | mk l r p =>
    cases l with
    | none => cases h
    | some l =>
      change some (TM2.stepAux (RankCoordinateTM.instructions l) r p) = some b at h
      cases h
      exact congrArg some (coordinate_aux ok s (RankCoordinateTM.instructions l) r p)

private def withPart (past : Bool) (s : Stacks) (part : List Unit) : Stacks :=
  if past then { s with past := part } else { s with future := part }

private abbrev zeros (n : Nat) : List RankCoordinateTM.Cell := List.replicate n (.bit false)

local macro "row_step" : tactic =>
  `(tactic| simp [step, config, stores, ready, fieldStacks, final, coordinateImage, status, instructions,
    jump, popUnit, reject, withPart, RankCoordinateTM.start, RankCoordinateTM.ready, RankCoordinateTM.config,
    RankCoordinateTM.stores, Option.elim, TM2.step, TM2.stepAux, Function.update] <;> congr <;> funext k <;>
    cases k with
    | coordinate k => cases k <;> rfl
    | part p => cases p <;> rfl
    | positive | negative | scratch => rfl)

private theorem next_coordinate (s : Stacks) (ok pos neg : Bool) (field : List RankInstanceTM.Token) :
    step (ready .next (status ok)
      { s with future := () :: s.future, positive := pos :: s.positive, negative := neg :: s.negative } field) =
      some (ready (.copy true) (status ok pos neg) s field) := by row_step

private theorem next_end (s : Stacks) (ok : Bool) (field : List RankInstanceTM.Token) :
    step (ready .next (status ok) { s with future := [] } field) =
      some (config none (status ok) { s with future := [] } (fieldStacks field)) := by row_step

private theorem copy_bit (past : Bool) (s : Stacks) (r : Register) (field : List RankInstanceTM.Token)
    (layout : List RankCoordinateTM.Cell) (units : List Unit) :
    step (ready (.copy past) (status r.okay r.positive r.negative)
      (withPart past s (() :: units)) field layout) =
      some (ready (.copy past) (status r.okay r.positive r.negative)
        (withPart past { s with scratch := () :: s.scratch } units) field (.bit false :: layout)) := by
  cases past <;> row_step

private theorem copy_end (past : Bool) (s : Stacks) (r : Register) (field : List RankInstanceTM.Token)
    (layout : List RankCoordinateTM.Cell) :
    step (ready (.copy past) (status r.okay r.positive r.negative) (withPart past s []) field layout) =
      some (ready (.restore past) (status r.okay r.positive r.negative) (withPart past s []) field layout) := by
  cases past <;> row_step

private theorem restore_bit (past : Bool) (s : Stacks) (r : Register) (field : List RankInstanceTM.Token)
    (layout : List RankCoordinateTM.Cell) (units : List Unit) :
    step (ready (.restore past) (status r.okay r.positive r.negative)
      (withPart past { s with scratch := () :: s.scratch } units) field layout) =
      some (ready (.restore past) (status r.okay r.positive r.negative)
        (withPart past s (() :: units)) field layout) := by
  cases past <;> row_step

private theorem restore_past_end (s : Stacks) (r : Register) (field : List RankInstanceTM.Token)
    (layout : List RankCoordinateTM.Cell) :
    step (ready (.restore true) (status r.okay r.positive r.negative) { s with scratch := [] } field layout) =
      some (ready (.copy false) (status r.okay r.positive r.negative) { s with scratch := [] } field
        (.marker :: layout)) := by row_step

private theorem restore_future_end (s : Stacks) (r : Register) (field : List RankInstanceTM.Token)
    (layout : List RankCoordinateTM.Cell) :
    step (ready (.restore false) (status r.okay r.positive r.negative) { s with scratch := [] } field layout) =
      some (coordinateImage r.okay { s with scratch := [] }
        (RankCoordinateTM.start field r.positive r.negative layout)) := by row_step

private theorem coordinate_result (ok : Bool) (s : Stacks) (v : RankCoordinateTM.Verdict)
    (field : List RankInstanceTM.Token) (layout : List RankCoordinateTM.Cell) :
    step (coordinateImage ok s
      (RankCoordinateTM.config none (RankCoordinateTM.status v) { counter := layout } (RankRowTM.start field []).stk)) =
      some (ready .clearAssignment (status (ok && v.okay)) s field layout) := by row_step

private theorem clear_bit (s : Stacks) (ok : Bool) (field : List RankInstanceTM.Token)
    (cell : RankCoordinateTM.Cell) (layout : List RankCoordinateTM.Cell) :
    step (ready .clearAssignment (status ok) s field (cell :: layout)) =
      some (ready .clearAssignment (status ok) s field layout) := by row_step

private theorem clear_end (s : Stacks) (ok : Bool) (field : List RankInstanceTM.Token) :
    step (ready .clearAssignment (status ok) s field) =
      some (ready .next (status ok) { s with past := () :: s.past } field) := by row_step

private theorem replicate_push {α : Type} (n : Nat) (a : α) (xs : List α) :
    List.replicate n a ++ a :: xs = List.replicate (n + 1) a ++ xs := by
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem copy_run (past : Bool) (s : Stacks) (r : Register) (field : List RankInstanceTM.Token)
    (layout : List RankCoordinateTM.Cell) (count : Nat) :
    RunsIn (ready (.copy past) (status r.okay r.positive r.negative)
      (withPart past s (List.replicate count ())) field layout)
      (ready (.restore past) (status r.okay r.positive r.negative)
        (withPart past { s with scratch := List.replicate count () ++ s.scratch } []) field (zeros count ++ layout))
      (count + 1) := by
  induction count generalizing s layout with
  | zero => exact one (copy_end past s r field layout)
  | succ count ih =>
    have first := one (copy_bit past s r field layout (List.replicate count ()))
    have rest := ih { s with scratch := () :: s.scratch } (.bit false :: layout)
    have all := thenRun first rest
    simpa only [replicate_push, List.replicate_succ, Nat.add_left_comm 1 count 1] using all

private theorem restore_run (past : Bool) (s : Stacks) (r : Register) (field : List RankInstanceTM.Token)
    (layout : List RankCoordinateTM.Cell) (units : List Unit) (count : Nat) :
    RunsIn (ready (.restore past) (status r.okay r.positive r.negative)
      (withPart past { s with scratch := List.replicate count () ++ s.scratch } units) field layout)
      (ready (.restore past) (status r.okay r.positive r.negative)
        (withPart past s (List.replicate count () ++ units)) field layout) count := by
  induction count generalizing units with
  | zero => exact ⟨⟨⟨0, rfl⟩, le_rfl⟩⟩
  | succ count ih =>
    have first := one (restore_bit past { s with scratch := List.replicate count () ++ s.scratch }
      r field layout units)
    have all := thenRun first (ih (() :: units))
    simpa only [replicate_push, List.replicate_succ, List.cons_append, Nat.add_comm 1 count] using all

private theorem copy_restore (past : Bool) (s : Stacks) (r : Register) (field : List RankInstanceTM.Token)
    (layout : List RankCoordinateTM.Cell) (count : Nat) :
    RunsIn (ready (.copy past) (status r.okay r.positive r.negative)
      (withPart past s (List.replicate count ())) field layout)
      (ready (.restore past) (status r.okay r.positive r.negative)
        (withPart past s (List.replicate count ())) field (zeros count ++ layout)) (2 * count + 1) := by
  have restore := restore_run past s r field (zeros count ++ layout) [] count
  rw [List.append_nil] at restore
  exact widen (thenRun (copy_run past s r field layout count) restore) (by omega)

private theorem clear_run (s : Stacks) (ok : Bool) (field : List RankInstanceTM.Token)
    (layout : List RankCoordinateTM.Cell) :
    RunsIn (ready .clearAssignment (status ok) s field layout)
      (ready .next (status ok) { s with past := () :: s.past } field) (layout.length + 1) := by
  induction layout with
  | nil => exact one (clear_end s ok field)
  | cons cell tail ih =>
    exact widen (thenRun (one (clear_bit s ok field cell tail)) ih) (by simp; omega)

private theorem marked_assignment {n : Nat} (j : Fin n) :
    RankCoordinateTM.assignment (zeroTranscript n) j = zeros (n - (j.val + 1)) ++ .marker :: zeros j.val := by
  unfold RankCoordinateTM.assignment zeroTranscript
  apply List.ext_getElem
  · simp; omega
  · intro k hleft hright
    have hkn : k < n := by simpa using hleft
    rw [List.getElem_reverse hleft, List.getElem_ofFn]
    simp only [List.length_ofFn, Fin.ext_iff]
    let tailCount := n - (j.val + 1)
    change (if n - 1 - k = j.val then .marker else .bit false) =
      (zeros tailCount ++ .marker :: zeros j.val)[k]
    by_cases h : k < tailCount
    · rw [List.getElem_append_left (by simpa using h), List.getElem_replicate]
      rw [ite_eq_right (by dsimp [tailCount] at h; omega)]
    · rw [List.getElem_append_right (by simpa using (Nat.le_of_not_gt h))]
      simp only [List.length_replicate]
      by_cases he : k = tailCount
      · have zero : k - tailCount = 0 := by omega
        have eq : n - 1 - k = j.val := by dsimp [tailCount] at he; omega
        simp only [eq, ite_true, zero, List.getElem_cons_zero]
      · have lt : tailCount < k := by omega
        have idx : k - tailCount = (k - tailCount - 1) + 1 := by omega
        have ne : n - 1 - k ≠ j.val := by dsimp [tailCount] at lt; omega
        simp only [ne, ite_false]
        conv_rhs => arg 2; rw [idx]
        rw [List.getElem_cons_succ, List.getElem_replicate]

private def beforeCoordinate {n : Nat} (j : Nat) (positive negative : List Bool)
    (C : BooleanCircuit n) (ok : Bool) : Cfg :=
  ready .next (status ok)
    { positive := positive, negative := negative, past := List.replicate j (), future := List.replicate (n - j) () }
    (RankInstanceTM.fieldCode C)

private theorem run_one_coordinate {n : Nat} (C : BooleanCircuit n) (j : Fin n) (ok pos neg : Bool)
    (positive negative : List Bool) :
    RunsIn (beforeCoordinate j.val (pos :: positive) (neg :: negative) C ok)
      (beforeCoordinate (j.val + 1) positive negative C (ok && RankSign.scanCoordinate C j pos neg))
      (iterationTime C) := by
  let later := n - (j.val + 1)
  let s : Stacks :=
    { positive := positive, negative := negative, past := List.replicate j.val (), future := List.replicate later () }
  let field := RankInstanceTM.fieldCode C
  let r := status ok pos neg
  let layout := RankCoordinateTM.assignment (zeroTranscript n) j
  have split : n - j.val = later + 1 := by dsimp [later]; omega
  have beginRun : RunsIn (beforeCoordinate j.val (pos :: positive) (neg :: negative) C ok)
      (ready (.copy true) r s field) 1 := by
    simpa only [beforeCoordinate, r, field, s, split, List.replicate_succ] using one (next_coordinate s ok pos neg field)
  have copyPast : RunsIn (ready (.copy true) r s field)
      (ready (.restore true) r s field (zeros j.val)) (2 * j.val + 1) := by
    simpa [withPart, r, s, status] using copy_restore true s r field [] j.val
  have marker : RunsIn (ready (.restore true) r s field (zeros j.val))
      (ready (.copy false) r s field (.marker :: zeros j.val)) 1 := by
    exact one (restore_past_end s r field (zeros j.val))
  have copyFuture : RunsIn (ready (.copy false) r s field (.marker :: zeros j.val))
      (ready (.restore false) r s field layout) (2 * later + 1) := by
    simpa only [withPart, s, Bool.false_eq_true, ite_false, r, status, later, layout, ← marked_assignment] using
      copy_restore false s r field (.marker :: zeros j.val) later
  have enter : RunsIn (ready (.restore false) r s field layout)
      (coordinateImage ok s (RankCoordinateTM.start field pos neg layout)) 1 := by
    exact one (restore_future_end s r field layout)
  obtain ⟨v, run, verdict⟩ := RankCoordinateTM.run_coordinate_resettable C j pos neg
  have loop := map_timed_run (coordinateImage ok s) (fun _ _ => coordinate_step_lift ok s pos neg) run
  have output := one (coordinate_result ok s v field layout)
  have finish := clear_run s (ok && v.okay) field layout
  have total := thenRun beginRun (thenRun copyPast (thenRun marker
    (thenRun copyFuture (thenRun enter (thenRun loop (thenRun output finish))))))
  rw [verdict] at total
  have layouts : layout.length = n := by simp [layout, RankCoordinateTM.assignment]
  have bounded := widen (q := iterationTime C) total (by unfold iterationTime; dsimp only [later]; rw [layouts]; omega)
  simpa only [beforeCoordinate, s, field, later, List.replicate_succ] using bounded

private theorem remaining_cons {n j : Nat} (hj : j < n) :
    (List.finRange n).drop j = ⟨j, hj⟩ :: (List.finRange n).drop (j + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hj), List.getElem_finRange]
  rfl

private theorem run_remainder {n : Nat} (C : BooleanCircuit n) (p q : Fin n → Bool)
    (positive negative : List Bool) (count j : Nat) (size : j + count = n) (ok : Bool) :
    let indices := (List.finRange n).drop j
    RunsIn (beforeCoordinate j (indices.map p ++ positive) (indices.map q ++ negative) C ok)
      (final n (RankInstanceTM.fieldCode C) positive negative
        (ok && indices.all (fun i => RankSign.scanCoordinate C i (p i) (q i))))
      (count * iterationTime C + 1) := by
  induction count generalizing j ok with
  | zero =>
    have eq : j = n := by omega
    subst j
    rw [show (List.finRange n).drop n = [] from List.drop_of_length_le (by simp)]
    simpa [beforeCoordinate, final] using
      one (next_end { positive := positive, negative := negative, past := List.replicate n () }
        ok (RankInstanceTM.fieldCode C))
  | succ count ih =>
    have hj : j < n := by omega
    rw [remaining_cons hj]
    let i : Fin n := ⟨j, hj⟩
    let indices := (List.finRange n).drop (j + 1)
    have first := run_one_coordinate C i ok (p i) (q i) (indices.map p ++ positive) (indices.map q ++ negative)
    have rest := ih (j + 1) (by omega) (ok && RankSign.scanCoordinate C i (p i) (q i))
    simpa only [List.map_cons, List.cons_append, List.all_cons, Bool.and_assoc, Nat.succ_mul, Nat.add_assoc,
      Nat.add_left_comm (iterationTime C) (count * iterationTime C) 1] using (thenRun first rest)

/-- Starting with the two relevant row prefixes, test all local input
coordinates. The signs after these prefixes and the compiled field are preserved. -/
theorem run_sign_row {n : Nat} (C : BooleanCircuit n) (p q : Fin n → Bool) (positive negative : List Bool) :
    Nonempty (EvalsToInTime machine.step
      (start n (RankInstanceTM.fieldCode C) (List.ofFn p ++ positive) (List.ofFn q ++ negative))
      (some (final n (RankInstanceTM.fieldCode C) positive negative
        ((List.finRange n).all fun i => RankSign.scanCoordinate C i (p i) (q i)))) (rowTime C)) := by
  change RunsIn _ _ _
  simpa only [beforeCoordinate, start, rowTime, List.drop_zero, List.ofFn_eq_map, Nat.sub_zero,
    List.replicate_zero, Bool.true_and] using
    run_remainder C p q positive negative n 0 (Nat.zero_add n) true

private theorem raw_row_prefix {n : Nat} (i : Fin n) (plane : List Bool) (h : plane.length = n * n) :
    (plane.drop (i.val * n)).take i.val = List.ofFn (ThresholdEncoding.readSign n plane i) := by
  have rowEnd : i.val * n + i.val ≤ plane.length := by
    rw [h]
    calc
      i.val * n + i.val ≤ (i.val + 1) * n := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_left i.isLt.le _
      _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_take_of_le]
    rw [List.length_drop]; omega
  · intro j hj hj'
    rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    unfold ThresholdEncoding.readSign ThresholdEncoding.readTable
    simp only [finProdFinEquiv_apply_val, List.getD_eq_getElem?_getD]
    have eq : j + n * i.val = i.val * n + j := by ac_rfl
    simp [eq, List.getElem?_eq_getElem (show i.val * n + j < plane.length from by
      have : j < i.val := by simpa only [List.length_ofFn] using hj'
      omega)]

/-- On a field's two raw sign rows, consume exactly the positions
strictly before that field, leaving diagonal padding and later rows unread. -/
theorem run_raw_row (I : ActualRankEncoding.Instance) (i : Fin I.queries) (positive negative : List Bool)
    (hp : positive.length = I.queries * I.queries) (hq : negative.length = I.queries * I.queries)
    (hs : ThresholdEncoding.readSigns I.queries (positive ++ negative) = I.signs) :
    let C := I.localCircuit i
    let field := RankInstanceTM.fieldCode C
    let offset := i.val * I.queries
    let verdict := (List.finRange i.val).all fun j =>
      RankSign.scanCoordinate C j (I.signs.positive i j) (I.signs.negative i j)
    Nonempty (EvalsToInTime machine.step
      (start i.val field (positive.drop offset) (negative.drop offset))
      (some (final i.val field (positive.drop (offset + i.val)) (negative.drop (offset + i.val)) verdict))
      (rowTime C)) := by
  have p : I.signs.positive = ThresholdEncoding.readSign I.queries positive := by
    rw [← hs, ThresholdEncoding.readSigns, RankHeaderTM.read_sign_append _ _ hp]
  have q : I.signs.negative = ThresholdEncoding.readSign I.queries negative := by
    rw [← hs, ThresholdEncoding.readSigns, ← hp, List.drop_append_length]
  have split (plane : List Bool) (h : plane.length = I.queries * I.queries) :
      List.ofFn (ThresholdEncoding.readSign I.queries plane i) ++ plane.drop (i.val * I.queries + i.val) =
      plane.drop (i.val * I.queries) := by
    rw [← raw_row_prefix i plane h, ← List.drop_drop, List.take_append_drop]
  simpa only [p, q, split positive hp, split negative hq] using
    run_sign_row (I.localCircuit i) (I.signs.positive i) (I.signs.negative i)
      (positive.drop (i.val * I.queries + i.val)) (negative.drop (i.val * I.queries + i.val))

private theorem outputTime_local_le (I : ActualRankEncoding.Instance) (i : Fin I.queries) :
    RankRowTM.outputTime (I.localCircuit i) ≤ RankRowTM.timeBound I := by
  have fieldTime := List.le_sum_of_mem
    (List.mem_map_of_mem (f := fun j => RankRowTM.fieldTime (I.localCircuit j)) (List.mem_finRange i))
  have fieldLength : (RankInstanceTM.fieldCode (I.localCircuit i)).length ≤ (RankInstanceTM.instanceCode I).length := by
    unfold RankInstanceTM.instanceCode
    rw [List.length_append, List.length_flatMap]
    have within := List.le_sum_of_mem
      (List.mem_map_of_mem (f := fun j => (RankInstanceTM.fieldCode (I.localCircuit j)).length) (List.mem_finRange i))
    omega
  unfold RankRowTM.outputTime RankRowTM.timeBound
  have hi := i.isLt
  omega

/-- The local field checks together use single-exponential time in
the raw instance length. This clock charges the coordinate sweeps. -/
theorem decoded_row_clocks {input : List Bool} {I : ActualRankEncoding.Instance}
    (hd : ActualRankEncoding.readInstance input = some I) :
    ((List.finRange I.queries).map (fun i => rowTime (I.localCircuit i))).sum ≤ 2 ^ (10 * input.length + 25) := by
  let L := input.length
  have hsize := ActualRankEncoding.readInstance_nodes hd
  have hq : I.queries ≤ L := by dsimp only [L]; omega
  have hrows := RankRowsTM.decoded_rows_clock hd (k := 0) (by positivity)
  simp only [RankRowsTM.timeBound, Nat.zero_add, Nat.one_mul] at hrows
  let B := 2 ^ (7 * L + 18)
  have hB : 16 ≤ B := Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) (show 4 ≤ 7 * L + 18 by omega)
  have hsmall : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have hwidth : I.queries ≤ 2 ^ L := hq.trans ((Nat.le_succ L).trans hsmall)
  have hmid : 2 ^ L ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
  have hterm (i : Fin I.queries) : rowTime (I.localCircuit i) ≤ 2 ^ (9 * L + 25) := by
    let C := I.localCircuit i
    have hi : i.val ≤ 2 ^ L := i.isLt.le.trans hwidth
    have hpow : 2 ^ (i.val - 1) ≤ 2 ^ L :=
      Nat.pow_le_pow_right (by decide) (by have := i.isLt; omega)
    have hout := outputTime_local_le I i
    have heval : RankCoordinateTM.iterationTime C ≤ 2 ^ (7 * L + 22) := by
      unfold RankCoordinateTM.iterationTime
      rw [show 7 * L + 22 = (7 * L + 18) + 4 by omega, pow_add]
      change 2 * RankRowTM.outputTime C + 8 * i.val + 10 ≤ B * 16
      change _ ≤ B at hrows
      change RankRowTM.outputTime C ≤ _ at hout
      have := hi.trans hmid
      omega
    have hmain := Nat.mul_le_mul hpow heval
    rw [← pow_add, show L + (7 * L + 22) = 8 * L + 22 by omega] at hmain
    have hlarge : 2 ^ L ≤ 2 ^ (8 * L + 22) := Nat.pow_le_pow_right (by decide) (by omega)
    have hconst : 6 ≤ 2 ^ (8 * L + 22) :=
      (show 6 ≤ 2 ^ 3 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hloop : iterationTime C ≤ 2 ^ (8 * L + 25) := by
      unfold iterationTime
      rw [show 8 * L + 25 = (8 * L + 22) + 3 by omega, pow_add]
      change _ ≤ 2 ^ (8 * L + 22) * 8
      omega
    have hi' : i.val + 1 ≤ 2 ^ L := (Nat.add_le_add_right (i.isLt.le.trans hq) 1).trans hsmall
    have hproduct := Nat.mul_le_mul hi' hloop
    rw [← pow_add, show L + (8 * L + 25) = 9 * L + 25 by omega] at hproduct
    have work : i.val * iterationTime C + 1 ≤ (i.val + 1) * iterationTime C := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (by unfold iterationTime; omega) _
    exact work.trans hproduct
  have hsum (indices : List (Fin I.queries)) :
      (indices.map (fun i => rowTime (I.localCircuit i))).sum ≤ indices.length * 2 ^ (9 * L + 25) := by
    induction indices with
    | nil => simp
    | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      exact (Nat.add_le_add (hterm i) ih).trans_eq (Nat.add_comm _ _)
  calc
    _ ≤ I.queries * 2 ^ (9 * L + 25) := by
      simpa only [List.length_finRange] using hsum (List.finRange I.queries)
    _ ≤ 2 ^ L * 2 ^ (9 * L + 25) := Nat.mul_le_mul_right (2 ^ (9 * L + 25)) hwidth
    _ = 2 ^ (10 * L + 25) := by rw [← pow_add, show L + (9 * L + 25) = 10 * L + 25 by omega]

end NPOracle.RankSignRowTM
