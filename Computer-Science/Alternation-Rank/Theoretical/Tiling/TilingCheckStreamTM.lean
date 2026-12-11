import Theoretical.Tiling.TilingCheckStreamTMModel
import Theoretical.Tiling.TilingLocalTestTM
import Theoretical.Tiling.TilingPairRequestsTMModel

namespace NPOracle.GridTiling.TilingCheckStreamTM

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

private def setWord (s : Tapes) (inc : Bool) (bits : List Bool) : Tapes :=
  { s with predicate := Function.update s.predicate inc bits }

local macro "check_step" : tactic =>
  `(tactic| simp [step, ready, config, instructions, jump, emit, readBit, readUnit, isLiteral, isWire, literalBit,
    readsField, setWord, emitted, unary, List.replicate_succ, TM2.step, TM2.stepAux, Function.update] <;>
    funext k <;> cases k with | predicate inc => cases inc <;> rfl | _ => rfl)

private theorem copy_bit (s : Tapes) (inc b : Bool) (xs : List Bool) :
    step (ready (.copy inc) (setWord s inc (b :: xs))) =
      some (ready (.copy inc) (setWord { s with savedWord := b :: s.savedWord, reversed := b :: s.reversed } inc xs)) := by
  cases inc <;> check_step

private theorem copy_end (s : Tapes) (inc : Bool) :
    step (ready (.copy inc) (setWord s inc [])) = some (ready (.restore inc) (setWord s inc [])) := by
  check_step

private theorem copy_run (s : Tapes) (inc : Bool) (xs : List Bool) :
    RunsIn (ready (.copy inc) (setWord s inc xs))
      (ready (.restore inc) (setWord (emitted { s with savedWord := xs.reverse ++ s.savedWord } xs) inc []))
      (xs.length+1) := by
  induction xs generalizing s with
  | nil => exact one (copy_end s inc)
  | cons b xs ih =>
    have h := thenRun (one (copy_bit s inc b xs)) (ih { s with savedWord := b :: s.savedWord, reversed := b :: s.reversed })
    simpa only [emitted, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length+1)] using h

private theorem restore_bit (s : Tapes) (inc b : Bool) (xs : List Bool) :
    step (ready (.restore inc) { s with savedWord := b :: xs }) =
      some (ready (.restore inc) (setWord { s with savedWord := xs } inc (b :: s.predicate inc))) := by
  cases inc <;> check_step

private theorem restore_end (s : Tapes) (inc : Bool) :
    step (ready (.restore inc) { s with savedWord := [] }) = some (ready .read { s with savedWord := [] }) := by
  check_step

private theorem restore_run (s : Tapes) (inc : Bool) (xs : List Bool) :
    RunsIn (ready (.restore inc) { s with savedWord := xs })
      (ready .read (setWord { s with savedWord := [] } inc (xs.reverse ++ s.predicate inc))) (xs.length+1) := by
  induction xs generalizing s with
  | nil => simpa [setWord] using one (restore_end s inc)
  | cons b xs ih =>
    have h := thenRun (one (restore_bit s inc b xs)) (ih (setWord s inc (b :: s.predicate inc)))
    simpa only [setWord, Function.update_self, Function.update_idem, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.length_cons, Nat.add_comm 1 (xs.length+1)] using h

private theorem field_run (s : Tapes) (inc : Bool) (hs : s.savedWord = []) :
    RunsIn (ready (.copy inc) s) (ready .read (emitted s (s.predicate inc))) (2*(s.predicate inc).length+2) := by
  have a := copy_run s inc (s.predicate inc)
  have b := restore_run (setWord (emitted s (s.predicate inc)) inc []) inc (s.predicate inc).reverse
  simp only [setWord, emitted, hs, Function.update_eq_self, Function.update_self, Function.update_idem,
    List.reverse_reverse, List.length_reverse, List.append_nil] at a b
  have h := thenRun a b
  have clock : (s.predicate inc).length+1+((s.predicate inc).length+1) = 2*(s.predicate inc).length+2 := by omega
  rw [clock] at h
  cases s
  simp_all only [emitted]

private theorem index_tick (s : Tapes) (n : Nat) :
    step (ready .wire { s with index := List.replicate (n+1) () }) =
      some (ready .wire { s with
        index := List.replicate n ()
        savedIndex := () :: s.savedIndex
        reversed := true :: s.reversed }) := by check_step

private theorem index_end (s : Tapes) :
    step (ready .wire { s with index := [] }) =
      some (ready .restoreIndex { s with index := [], reversed := false :: s.reversed }) := by check_step

private theorem index_run (s : Tapes) (n : Nat) :
    RunsIn (ready .wire { s with index := List.replicate n () })
      (ready .restoreIndex (emitted { s with index := [], savedIndex := List.replicate n () ++ s.savedIndex } (unary n)))
      (n+1) := by
  induction n generalizing s with
  | zero => exact one (index_end s)
  | succ n ih =>
    have h := thenRun (one (index_tick s n)) (ih { s with savedIndex := () :: s.savedIndex, reversed := true :: s.reversed })
    have u : unary (n+1) = true :: unary n := by simp [unary, List.replicate_succ]
    simpa only [u, emitted, List.replicate_succ', List.reverse_cons, List.append_assoc, List.singleton_append,
      List.nil_append, Nat.add_comm 1 (n+1)] using h

private theorem index_restore_bit (s : Tapes) (n : Nat) :
    step (ready .restoreIndex { s with savedIndex := List.replicate (n+1) () }) =
      some (ready .restoreIndex { s with savedIndex := List.replicate n (), index := () :: s.index }) := by check_step

private theorem index_restore_end (s : Tapes) :
    step (ready .restoreIndex { s with savedIndex := [] }) = some (ready .read { s with savedIndex := [] }) := by
  check_step

private theorem index_restore (s : Tapes) (n : Nat) :
    RunsIn (ready .restoreIndex { s with savedIndex := List.replicate n () })
      (ready .read { s with savedIndex := [], index := List.replicate n () ++ s.index }) (n+1) := by
  induction n generalizing s with
  | zero => exact one (index_restore_end s)
  | succ n ih =>
    have h := thenRun (one (index_restore_bit s n)) (ih { s with index := () :: s.index })
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append, Nat.add_comm 1 (n+1)] using h

private theorem wire_run (s : Tapes) (i : Nat) (hi : s.index = List.replicate i ()) (hs : s.savedIndex = []) :
    RunsIn (ready .wire (emitted s [false,true,false]))
      (ready .read (emitted s (TilingFormulaEncoding.wire i))) (2*i+2) := by
  have a := index_run (emitted s [false,true,false]) i
  have b := index_restore (emitted { s with index := [] } (TilingFormulaEncoding.wire i)) i
  simp only [emitted, hs, List.append_nil, TilingFormulaEncoding.wire, FormulaWireBlockTM.atomBits,
    List.reverse_append, List.append_assoc] at a b
  simp only [← hi] at a b
  have h := thenRun a b
  have clock : i+1+(i+1) = 2*i+2 := by omega
  rw [clock] at h
  cases s
  simp_all only [emitted, TilingFormulaEncoding.wire, FormulaWireBlockTM.atomBits, List.reverse_append, List.append_assoc]

private theorem read_literal (s : Tapes) (b : Bool) (rest : List Piece) :
    step (ready .read { s with pattern := .field (.literal b) :: rest }) =
      some (ready .read (emitted { s with pattern := rest } [b])) := by check_step

private theorem read_wire (s : Tapes) (rest : List Piece) :
    step (ready .read { s with pattern := .wire :: rest }) =
      some (ready .wire (emitted { s with pattern := rest } [false,true,false])) := by check_step

private def testedField (inc : Bool) : FormulaSpliceTM.Field := if inc then .first else .second

private theorem read_field (s : Tapes) (inc : Bool) (rest : List Piece) :
    step (ready .read { s with pattern := .field (.copy (testedField inc)) :: rest }) =
      some (ready (.copy inc) { s with pattern := rest }) := by
  cases inc <;> unfold testedField <;> check_step

private theorem read_third (s : Tapes) (rest : List Piece) :
    step (ready .read { s with pattern := .field (.copy .third) :: rest }) =
      some (ready .read { s with pattern := rest }) := by check_step

private theorem read_end (s : Tapes) :
    step (ready .read { s with pattern := [] }) =
      some (ready .test { s with pattern := [], index := () :: s.index }) := by check_step

private theorem piece_run (s : Tapes) (p : Piece) (rest : List Piece) (i : Nat)
    (hi : s.index = List.replicate i ()) (hs : s.savedWord = []) (hu : s.savedIndex = []) :
    RunsIn (ready .read { s with pattern := p :: rest }) (ready .read (emitted { s with pattern := rest }
      (p.bits s.predicate i))) (3 + 2 * (p.bits s.predicate i).length) := by
  cases p with
  | wire =>
    refine widen (thenRun (one (read_wire s rest)) (wire_run { s with pattern := rest } i hi hu)) ?_
    simp [Piece.bits, TilingFormulaEncoding.wire, FormulaWireBlockTM.atomBits, unary]
    omega
  | field p =>
    cases p with
    | literal b => exact widen (one (read_literal s b rest)) (by simp [Piece.bits])
    | copy f =>
      cases f with
      | first => exact widen (thenRun (one (read_field s true rest)) (field_run { s with pattern := rest } true hs)) (by
          simp [Piece.bits]
          omega)
      | second => exact widen (thenRun (one (read_field s false rest)) (field_run { s with pattern := rest } false hs)) (by
          simp [Piece.bits]
          omega)
      | third => exact widen (one (read_third s rest)) (by simp [Piece.bits])

private theorem pattern_run (s : Tapes) (p : List Piece) (i : Nat)
    (hi : s.index = List.replicate i ()) (hs : s.savedWord = []) (hu : s.savedIndex = []) :
    RunsIn (ready .read { s with pattern := p })
      (ready .test (emitted { s with pattern := [], index := List.replicate (i+1) () }
        (p.flatMap (Piece.bits s.predicate i)))) (3*p.length + 2*(p.flatMap (Piece.bits s.predicate i)).length+1) := by
  induction p generalizing s with
  | nil => simpa [emitted, List.replicate_succ, hi] using one (read_end s)
  | cons p rest ih =>
    have h := thenRun (piece_run s p rest i hi hs hu) (ih (emitted s (p.bits s.predicate i)) hi hs hu)
    have clock : 3 + 2*(p.bits s.predicate i).length +
        (3*rest.length+2*(rest.flatMap (Piece.bits s.predicate i)).length+1) =
      3*(rest.length+1)+2*((p.bits s.predicate i).length+(rest.flatMap (Piece.bits s.predicate i)).length)+1 := by omega
    dsimp only [emitted] at h
    rw [clock] at h
    simpa only [emitted, List.length_cons, List.flatMap_cons, List.length_append, List.reverse_append,
      List.append_assoc] using h

private theorem test_step (s : Tapes) (t : TilingLocalTestTM.Test) (ts : List TilingLocalTestTM.Test) :
    step (ready .test { s with tests := t :: ts }) =
      some (config (some (.prepare t)) { test := some t } { s with tests := ts }) := by check_step

local macro "prepare_check_step" : tactic =>
  `(tactic| simp [step, ready, config, instructions, jump, loadPattern, template, literals,
    TilingLocalTestTM.Test.pattern, TilingLocalTestTM.literals, TilingFormulaEncoding.literal,
    TilingLegalTM.orPair, TilingLegalTM.negTag, TilingComparisonTM.pairHeader, TilingComparisonTM.orHeader,
    TilingComparisonTM.andHeader, unary, TM2.step, TM2.stepAux, Function.update] <;>
    funext k <;> cases k <;> rfl)

private theorem prepare_step (s : Tapes) (t : TilingLocalTestTM.Test) :
    step (config (some (.prepare t)) { test := some t } { s with pattern := [] }) =
      some (ready .read { s with pattern := template t }) := by
  cases t with
  | forbidden allowed yes no => cases allowed <;> prepare_check_step
  | presence | literal => prepare_check_step

private theorem no_test (s : Tapes) :
    step (ready .test { s with tests := [] }) = some (ready .finish { s with tests := [] }) := by check_step

private theorem template_length (t : TilingLocalTestTM.Test) : (template t).length ≤ 80 := by
  cases t with
  | forbidden p y n => cases p <;> decide +revert
  | _ => decide +revert

private theorem tests_run (s : Tapes) (ts : List TilingLocalTestTM.Test) (i : Nat)
    (hi : s.index = List.replicate i ()) (hp : s.pattern = [])
    (hs : s.savedWord = []) (hu : s.savedIndex = []) :
    RunsIn (ready .test { s with tests := ts })
      (ready .finish (emitted { s with tests := [], index := List.replicate (i+ts.length) () }
        (result s.predicate i ts))) (260*ts.length+2*(result s.predicate i ts).length+1) := by
  induction ts generalizing s i with
  | nil => simpa [result, hi, emitted] using one (no_test s)
  | cons t ts ih =>
    let s₀ := { s with tests := ts }
    let out := (template t).flatMap (Piece.bits s.predicate i)
    let s₁ := emitted { s with tests := ts, index := List.replicate (i+1) () } out
    have a := one (test_step s t ts)
    have b := one (prepare_step s₀ t)
    have c := pattern_run s₀ (template t) i hi hs hu
    have d := ih s₁ (i+1) rfl hp hs hu
    simp only [s₀, hp] at a b c
    dsimp only [s₁, emitted] at d
    simp only [hp] at d
    have h := thenRun a (thenRun b (thenRun c d))
    have clock : 1 + (1 + (3*(template t).length+2*out.length+1+
        (260*ts.length+2*(result s.predicate (i+1) ts).length+1))) ≤
        260*(ts.length+1)+2*(out.length+(result s.predicate (i+1) ts).length)+1 := by
      have len := template_length t
      omega
    have run := widen h clock
    have ieq : i + 1 + ts.length = i + (ts.length + 1) := by omega
    simpa only [s₁, out, hp, emitted, result, List.length_cons, List.length_append, List.reverse_append,
      List.append_assoc, ieq] using run

private theorem finish_bit (s : Tapes) (b : Bool) (xs out : List Bool) :
    step (ready .finish { s with reversed := b :: xs, output := out }) =
      some (ready .finish { s with reversed := xs, output := b :: out }) := by check_step

private theorem finish_end (s : Tapes) :
    step (ready .finish { s with reversed := [] }) = some (config none {} { s with reversed := [] }) := by
  check_step

private theorem finish_run (s : Tapes) (xs out : List Bool) :
    RunsIn (ready .finish { s with reversed := xs, output := out })
      (config none {} { s with reversed := [], output := xs.reverse ++ out }) (xs.length+1) := by
  induction xs generalizing out with
  | nil => exact one (finish_end { s with output := out })
  | cons b xs ih =>
    have h := thenRun (one (finish_bit s b xs out)) (ih (b :: out))
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (xs.length+1)] using h

/-- Stream all tests in order while advancing the unary wire slot once per
test. The incoming and outgoing formula tapes remain available for reuse. -/
theorem run_check_stream (predicates : Bool → List Bool) (i : Nat) (ts : List TilingLocalTestTM.Test) :
    Nonempty (EvalsToInTime machine.step (start predicates i ts) (some (final predicates i ts))
      (timeBound predicates i ts)) ∧ machine.step (final predicates i ts) = none := by
  let s : Tapes := { predicate := predicates, index := List.replicate i () }
  have a := tests_run s ts i rfl rfl rfl rfl
  have b := finish_run { s with index := List.replicate (i+ts.length) () } (result predicates i ts).reverse []
  dsimp only [s, emitted] at a b
  simp only [List.reverse_reverse, List.length_reverse, List.append_nil] at a b
  refine ⟨widen (thenRun a b) ?_, rfl⟩
  unfold timeBound
  omega

local macro "agreement_simp" : tactic =>
  `(tactic|
    simp [template, TilingLocalTestTM.Test.pattern, TilingLocalTestTM.Test.result, TilingLocalTestTM.literals,
      literals, Piece.bits, TilingFormulaEncoding.agree, TilingFormulaEncoding.both, TilingFormulaEncoding.either,
      TilingFormulaEncoding.all, TilingFormulaEncoding.any, TilingFormulaEncoding.neg, TilingFormulaEncoding.literal,
      TilingLegalTM.orPair, TilingLegalTM.negTag, TilingComparisonTM.pairHeader, TilingComparisonTM.andHeader,
      TilingComparisonTM.orHeader, unary, List.finRange_succ, List.append_assoc])

/-- A template expands to the exact bytes of the corresponding agreement
between the slot wire and its test. -/
theorem template_eq_agree (predicates : Bool → List Bool) (i : Nat) (t : TilingLocalTestTM.Test) :
    (template t).flatMap (Piece.bits predicates i) =
      TilingFormulaEncoding.agree (TilingFormulaEncoding.wire i) (t.result (predicates true) (predicates false)) := by
  cases t with
  | forbidden p yes no => cases p <;> agreement_simp
  | presence | literal => agreement_simp

private theorem piece_length (predicates : Bool → List Bool) (i : Nat) (p : Piece) :
    (p.bits predicates i).length ≤ i + (predicates true).length + (predicates false).length + 4 := by
  cases p with
  | wire => simp [Piece.bits, TilingFormulaEncoding.wire, FormulaWireBlockTM.atomBits, unary]; omega
  | field f =>
    cases f with
    | literal b => simp [Piece.bits]
    | copy field => cases field <;> simp [Piece.bits] <;> omega

private theorem flatMap_length_bound (predicates : Bool → List Bool) (i : Nat) (p : List Piece) :
    (p.flatMap (Piece.bits predicates i)).length ≤
      p.length * (i + (predicates true).length + (predicates false).length + 4) := by
  induction p with
  | nil => simp
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append, Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add (piece_length predicates i p) ih).trans_eq (Nat.add_comm _ _)

private theorem stream_length_bound (predicates : Bool → List Bool) (i : Nat) (ts : List TilingLocalTestTM.Test) :
    (result predicates i ts).length ≤
      80*ts.length*(i + ts.length + (predicates true).length + (predicates false).length + 4) := by
  induction ts generalizing i with
  | nil => simp [result]
  | cons t ts ih =>
    let m := i + (ts.length+1) + (predicates true).length + (predicates false).length + 4
    have a : ((template t).flatMap (Piece.bits predicates i)).length ≤ 80*m :=
      (flatMap_length_bound predicates i (template t)).trans
      (Nat.mul_le_mul (template_length t) (by unfold m; omega))
    have b : (result predicates (i+1) ts).length ≤ 80*ts.length*m := by
      simpa only [m, Nat.add_right_comm i 1 ts.length, Nat.add_assoc] using ih (i+1)
    simp only [result, List.length_append, List.length_cons]
    change _ ≤ 80*(ts.length+1)*m
    have eq : 80*m + 80*ts.length*m = 80*(ts.length+1)*m := by ring
    exact (Nat.add_le_add a b).trans_eq eq

theorem timeBound_polynomial (predicates : Bool → List Bool) (i : Nat) (ts : List TilingLocalTestTM.Test) :
    timeBound predicates i ts ≤
      300*(ts.length+1+80*ts.length*(i + ts.length + (predicates true).length + (predicates false).length + 4)) := by
  unfold timeBound
  exact Nat.mul_le_mul_left _ (by have h := stream_length_bound predicates i ts; omega)

theorem result_ofFn (predicates : Bool → List Bool) {n : Nat} (i : Nat) (tests : Fin n → TilingLocalTestTM.Test) :
    result predicates i (List.ofFn tests) = (List.finRange n).flatMap fun j =>
      (template (tests j)).flatMap (Piece.bits predicates (i + j.val)) := by
  induction n generalizing i with
  | zero => simp [result]
  | succ n ih =>
    rw [List.ofFn_succ, result, List.finRange_succ, List.flatMap_cons, ih]
    simp only [List.flatMap_map, Fin.val_zero, Nat.add_zero]
    congr 1
    apply List.flatMap_congr
    intro j _
    have index : i + 1 + j.val = i + j.succ.val := by simp [Fin.val_succ]; omega
    rw [index]

private theorem pairSlot_val (w d : Nat) (m : Matching) (j : Fin (d*d)) :
    (pairSlot w d m j).val = d + (matchingSlots m).val * (d*d) + j.val := by
  change d + (↑(finProdFinEquiv (finProdFinEquiv.symm j)) + (d*d) * (matchingSlots m).val) = _
  rw [Equiv.apply_symm_apply, Nat.mul_comm (d*d)]
  omega

/-- The consecutive wire numbers match the original layout for every tile
pair of this matching. The two predicate tapes contain the exact endpoint
formulas. -/
theorem result_eq_matching_checks {w d : Nat} (T : Instance w d) (tile : Fin d) (m : Matching)
    (predicates : Bool → List Bool)
    (incoming : predicates true = TilingFormulaEncoding.incoming T m)
    (outgoing : predicates false = TilingFormulaEncoding.outgoing T m) :
    result predicates (firstWire w d m) (TilingPairRequestsTM.gridRequests T m tile) =
      (List.finRange (d*d)).flatMap fun j =>
        TilingFormulaEncoding.checkTests T tile (pairSlot w d m j) := by
  unfold TilingPairRequestsTM.gridRequests
  rw [result_ofFn]
  apply List.flatMap_congr
  intro j _
  rw [template_eq_agree, incoming, outgoing]
  have e : firstWire w d m + j.val = (w + w + 1) + (Fintype.card (Feature w) + (pairSlot w d m j).val) := by
    rw [pairSlot_val]
    unfold firstWire
    omega
  rw [e]
  have slot : (standardLayout w d).check.symm (pairSlot w d m j) = .inr (m, finProdFinEquiv.symm j) :=
    (standardLayout w d).check.symm_apply_apply _
  unfold TilingFormulaEncoding.checkTests
  rw [slot]
  obtain ⟨a, b⟩ := finProdFinEquiv.symm j
  cases permittedBit : permitted T m.1 a b <;>
    simp [TilingLocalTestTM.Test.result, TilingFormulaEncoding.check, permittedBit]

end NPOracle.GridTiling.TilingCheckStreamTM
