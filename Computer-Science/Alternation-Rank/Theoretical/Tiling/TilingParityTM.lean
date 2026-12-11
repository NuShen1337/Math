import Theoretical.Tiling.TilingParityTMModel

namespace NPOracle.GridTiling.TilingParityTM

open Turing StateTransition ThresholdEncoding TilingFormulaEncoding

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

private theorem both_bytes (p q : List Bool) :
    both p q = TilingComparisonTM.pairHeader ++ p ++ q := by
  simp [both, all, TilingComparisonTM.pairHeader, TilingComparisonTM.andHeader,
    List.finRange_succ, List.append_assoc]

private theorem either_bytes (p q : List Bool) :
    either p q = TilingLegalTM.orPair ++ p ++ q := by
  simp [either, any, TilingLegalTM.orPair, TilingComparisonTM.orHeader,
    List.finRange_succ, List.append_assoc]

private def scale (m : Matching) : Nat := if m.1 then 1 else 2

private theorem parity_bits (n : Nat) (m : Matching) :
    parity (n + 1) m = initialBits ++ unary ((n + 1) * scale m - 1) ++
      middleBits m.2 ++ unary ((n + 1) * scale m - 1) ++ finalBits m.2 := by
  have h : axisBase (n + 1) m.1 + n = (n + 1) * scale m - 1 := by
    cases m with
    | mk axis phase =>
      cases axis <;> simp [axisBase, scale, Nat.mul_succ]
  simp only [parity, lowWire, agree, either_bytes, both_bytes, h, wire, FormulaWireBlockTM.atomBits]
  simp [initialBits, middleBits, finalBits, TilingLegalTM.negTag, neg, List.append_assoc]

theorem parity_length (w : Nat) (m : Matching) : (parity w m).length ≤ 40 * (w + 1) := by
  cases w with
  | zero =>
    simp [parity, lowWire, agree, both_bytes, either_bytes, TilingLegalTM.orPair,
      TilingComparisonTM.pairHeader, TilingComparisonTM.andHeader, TilingComparisonTM.orHeader,
      literal, neg, unary]
  | succ n =>
    rw [parity_bits]
    have h : (n + 1) * scale m - 1 ≤ 2 * (n + 1) := by
      unfold scale
      split <;> omega
    simp [initialBits, middleBits, finalBits, TilingLegalTM.orPair, TilingLegalTM.negTag,
      TilingComparisonTM.pairHeader, TilingComparisonTM.andHeader, TilingComparisonTM.orHeader,
      literal, unary]
    omega

local macro "parity_step" : tactic =>
  `(tactic| simp [step, ready, config, instructions, readUnit, jump, emit, emitted,
    initialBits, middleBits, finalBits, parity, lowWire, agree, both_bytes, either_bytes,
    TilingLegalTM.orPair, TilingLegalTM.negTag, TilingComparisonTM.pairHeader,
    TilingComparisonTM.andHeader, TilingComparisonTM.orHeader, neg, literal, unary,
    TM2.step, TM2.stepAux, Function.update, scale, List.replicate_succ] <;>
    funext k <;> cases k <;> rfl)

private theorem index_bit (m : Matching) (s : Tapes) (n i : Nat) :
    step (ready (.index m) { s with width := List.replicate (n + 1) (), index := List.replicate i () }) =
      some (ready (.index m) { s with
        width := List.replicate n ()
        index := List.replicate (i + scale m) ()
        savedWidth := () :: s.savedWidth }) := by
  cases m with
  | mk axis phase => cases axis <;> parity_step

private theorem index_end (m : Matching) (s : Tapes) (i : Nat) :
    step (ready (.index m) { s with width := [], index := List.replicate i () }) =
      some (ready (.restoreWidth m) { s with width := [], index := List.replicate (i - 1) () }) := by
  cases i <;> parity_step

private theorem index_run (m : Matching) (s : Tapes) (n i : Nat) :
    RunsIn (ready (.index m) { s with width := List.replicate n (), index := List.replicate i () })
      (ready (.restoreWidth m) { s with
        width := []
        index := List.replicate (i + n * scale m - 1) ()
        savedWidth := List.replicate n () ++ s.savedWidth })
      (n + 1) := by
  induction n generalizing s i with
  | zero => simpa using one (index_end m s i)
  | succ n ih =>
    have h := thenRun (one (index_bit m s n i)) (ih { s with savedWidth := () :: s.savedWidth } (i + scale m))
    have index : i + scale m + n * scale m = i + (n + 1) * scale m := by rw [Nat.add_mul]; omega
    simpa only [index, List.replicate_succ', List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (n + 1)] using h

private theorem restore_width_bit (m : Matching) (s : Tapes) (n : Nat) :
    step (ready (.restoreWidth m) { s with savedWidth := List.replicate (n + 1) () }) =
      some (ready (.restoreWidth m) { s with savedWidth := List.replicate n (), width := () :: s.width }) := by
  parity_step

private theorem restore_width_end (m : Matching) (s : Tapes) :
    step (ready (.restoreWidth m) { s with savedWidth := [] }) =
      some (ready (.wire m.2 false) (emitted { s with savedWidth := [] } initialBits)) := by parity_step

private theorem restore_width (m : Matching) (s : Tapes) (n : Nat) :
    RunsIn (ready (.restoreWidth m) { s with savedWidth := List.replicate n () })
      (ready (.wire m.2 false) (emitted { s with savedWidth := [], width := List.replicate n () ++ s.width }
        initialBits)) (n + 1) := by
  induction n generalizing s with
  | zero => exact one (restore_width_end m s)
  | succ n ih =>
    have h := thenRun (one (restore_width_bit m s n)) (ih { s with width := () :: s.width })
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (n + 1)] using h

private theorem wire_bit (phase second : Bool) (s : Tapes) (n : Nat) :
    step (ready (.wire phase second) { s with index := List.replicate (n + 1) () }) =
      some (ready (.wire phase second) { s with
        index := List.replicate n ()
        savedIndex := if second then s.savedIndex else () :: s.savedIndex
        reversed := true :: s.reversed }) := by
  cases second <;> parity_step

private theorem wire_end (phase second : Bool) (s : Tapes) :
    step (ready (.wire phase second) { s with index := [] }) =
      some (ready (if second then .finish else .restoreIndex phase)
        (emitted { s with index := [] } (if second then false :: finalBits phase else [false]))) := by
  cases second <;> cases phase <;> parity_step

private theorem wire_run (phase second : Bool) (s : Tapes) (n : Nat) :
    RunsIn (ready (.wire phase second) { s with index := List.replicate n () })
      (ready (if second then .finish else .restoreIndex phase) (emitted
        { s with index := [], savedIndex := if second then s.savedIndex else List.replicate n () ++ s.savedIndex }
        (unary n ++ if second then finalBits phase else []))) (n + 1) := by
  induction n generalizing s with
  | zero =>
    cases second
    · exact one (wire_end phase false s)
    · exact one (wire_end phase true s)
  | succ n ih =>
    have h := thenRun (one (wire_bit phase second s n))
      (ih { s with savedIndex := if second then s.savedIndex else () :: s.savedIndex, reversed := true :: s.reversed })
    have eq : unary (n + 1) = true :: unary n := by simp [unary, List.replicate_succ]
    cases second <;>
      simpa only [eq, emitted, List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.replicate_succ', List.nil_append, Nat.add_comm 1 (n + 1), Bool.false_eq_true, ite_false, ite_true] using h

private theorem restore_index_bit (phase : Bool) (s : Tapes) (n : Nat) :
    step (ready (.restoreIndex phase) { s with savedIndex := List.replicate (n + 1) () }) =
      some (ready (.restoreIndex phase) { s with savedIndex := List.replicate n (), index := () :: s.index }) := by
  parity_step

private theorem restore_index_end (phase : Bool) (s : Tapes) :
    step (ready (.restoreIndex phase) { s with savedIndex := [] }) =
      some (ready (.wire phase true) (emitted { s with savedIndex := [] } (middleBits phase))) := by
  parity_step

private theorem restore_index (phase : Bool) (s : Tapes) (n : Nat) :
    RunsIn (ready (.restoreIndex phase) { s with savedIndex := List.replicate n () })
      (ready (.wire phase true) (emitted { s with savedIndex := [], index := List.replicate n () ++ s.index }
        (middleBits phase))) (n + 1) := by
  induction n generalizing s with
  | zero => exact one (restore_index_end phase s)
  | succ n ih =>
    have h := thenRun (one (restore_index_bit phase s n)) (ih { s with index := () :: s.index })
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (n + 1)] using h

private theorem finish_bit (s : Tapes) (b : Bool) (xs out : List Bool) :
    step (ready .finish { s with reversed := b :: xs, output := out }) =
      some (ready .finish { s with reversed := xs, output := b :: out }) := by parity_step

private theorem finish_end (s : Tapes) :
    step (ready .finish { s with reversed := [] }) = some (config none { s with reversed := [] }) := by
  parity_step

private theorem finish_run (s : Tapes) (xs out : List Bool) :
    RunsIn (ready .finish { s with reversed := xs, output := out })
      (config none { s with reversed := [], output := xs.reverse ++ out }) (xs.length + 1) := by
  induction xs generalizing out with
  | nil => exact one (finish_end { s with output := out })
  | cons b xs ih =>
    have h := thenRun (one (finish_bit s b xs out)) (ih (b :: out))
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (xs.length + 1)] using h

/-- A finite TM2 emits the parity predicate from unary width and the two
matching flags, restores the width, and halts in linear time. -/
theorem run_parity (w : Nat) (m : Matching) :
    Nonempty (EvalsToInTime machine.step (start w m) (some (final w m)) (timeBound w)) ∧
      machine.step (final w m) = none := by
  refine ⟨?_, rfl⟩
  cases w with
  | zero =>
    have a : step (start 0 m) = some (ready .finish (emitted {} (parity 0 m))) := by
      rcases m with ⟨axis, b⟩
      cases b <;> unfold start <;> parity_step
    have b := finish_run {} (parity 0 m).reverse []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at b
    exact widen (thenRun (one a) b) (by unfold timeBound; have h := parity_length 0 m; omega)
  | succ n =>
    let w := n + 1
    let i := w * scale m - 1
    let width := List.replicate w ()
    let index := List.replicate i ()
    let s : Tapes := { width }
    have a : step (start w m) = some (ready (.index m) s) := by
      unfold start s width w
      parity_step
    have b := index_run m {} w 0
    have c := restore_width m { index } w
    have d := wire_run m.2 false (emitted s initialBits) i
    have e := restore_index m.2 (emitted (emitted s initialBits) (unary i)) i
    have f := wire_run m.2 true (emitted (emitted (emitted s initialBits) (unary i)) (middleBits m.2)) i
    dsimp only [emitted, s] at b c d e f
    simp only [Nat.zero_add, List.append_nil, Bool.false_eq_true, ite_false, ite_true] at b c d e f
    have h := thenRun (one a) (thenRun b (thenRun c (thenRun d (thenRun e f))))
    change RunsIn _ (ready .finish
      (emitted (emitted (emitted (emitted s initialBits) (unary i)) (middleBits m.2))
        (unary i ++ finalBits m.2))) _ at h
    have p : ready .finish (emitted (emitted (emitted (emitted s initialBits) (unary i)) (middleBits m.2))
        (unary i ++ finalBits m.2)) = ready .finish { s with reversed := (parity w m).reverse } := by
      simp [parity_bits, w, i, emitted, s, List.append_assoc]
    rw [p] at h
    have g := finish_run s (parity w m).reverse []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at g
    have ni : i ≤ 2 * w := by
      unfold i scale
      split <;> omega
    exact widen (thenRun h g) (by
      change _ ≤ timeBound w
      unfold timeBound
      have len := parity_length w m
      omega)

end NPOracle.GridTiling.TilingParityTM
