import Theoretical.Tiling.TilingLegalCompilerTMModel
import Theoretical.Tiling.TilingLegalInput

namespace NPOracle.GridTiling.TilingLegalCompilerTM

open Turing StateTransition ThresholdEncoding

private abbrev step : Cfg → Option Cfg := TM2.step instructions
private abbrev RunsIn (x y : Cfg) (n : Nat) : Prop := Nonempty (EvalsToInTime step x (some y) n)

private theorem one {x y : Cfg} (h : step x = some y) : RunsIn x y 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {x y z : Cfg} {m n : Nat} (h : RunsIn x y m) (k : RunsIn y z n) :
    RunsIn x z (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step m n x y (some z) h k⟩

private theorem widen {x y : Cfg} {m n : Nat} (h : RunsIn x y m) (b : m ≤ n) : RunsIn x y n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans b⟩⟩

private def inputFrame (raw : List Bool) (corner : Bool) : Tapes
  | .input => raw
  | .legal (.inl .corner) => [corner]
  | _ => []

private def mergeArith (frame : Tapes) (c : TilingSideTM.Cfg) : Tapes
  | .arithmetic k => c.stk k
  | k => frame k

private theorem image_arith (s : Tapes) (c : TilingSideTM.Cfg) :
    StackPhaseLink.image arithmeticPhase s c =
      ⟨some (c.l.elim .afterArithmetic Label.arithmetic), .inl c.var, mergeArith s c⟩ := by
  have p : Function.Injective arithmeticPhase.slot := by intro a b e; cases e; rfl
  have h := StackPhaseLink.place_agrees arithmeticPhase p s (mergeArith s c) c.stk
    (fun k => rfl) (fun k hk => by cases k with
      | arithmetic k => exact False.elim (hk ⟨k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def mergeLegal (frame : Tapes) (c : TilingLegalTM.Cfg) : Tapes
  | .legal j => c.stk j
  | .arithmetic k => frame (.arithmetic k)
  | .input => frame .input
  | .scratch => frame .scratch

private theorem image_legal (s : Tapes) (c : TilingLegalTM.Cfg) :
    StackPhaseLink.image legalPhase s c =
      ⟨some (c.l.elim .done Label.legal), .inr c.var, mergeLegal s c⟩ := by
  have p : Function.Injective legalPhase.slot := by intro a b e; cases e; rfl
  have h := StackPhaseLink.place_agrees legalPhase p s (mergeLegal s c) c.stk
    (fun k => rfl) (fun k hk => by cases k with
      | legal k => exact False.elim (hk ⟨k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def source (s : Tapes) : Pass → List Bool
  | .input => s .input
  | .inputReverse | .previousReverse => s .scratch
  | .side => s (.arithmetic .side)
  | .previous => s (.arithmetic .predecessor)

private def destination (s : Tapes) : Pass → List Bool
  | .input | .previous => s .scratch
  | .inputReverse => s (.arithmetic .raw)
  | .side => s (.legal (.inl (.word .side)))
  | .previousReverse => s (.legal (.inl (.word .previous)))

private def moveTapes (src dst : List Bool) (s : Tapes) : Pass → Tapes
  | .input => Function.update (Function.update s .input src) .scratch dst
  | .inputReverse => Function.update (Function.update s .scratch src) (.arithmetic .raw) dst
  | .side => Function.update (Function.update s (.arithmetic .side) src) (.legal (.inl (.word .side))) dst
  | .previous => Function.update (Function.update s (.arithmetic .predecessor) src) .scratch dst
  | .previousReverse => Function.update (Function.update s .scratch src) (.legal (.inl (.word .previous))) dst

local macro "link_step" : tactic =>
  `(tactic| simp [step, ready, instructions, jump, readBit, savedBit, widthCopy, moveCode,
    moveTapes, mergeArith, inputFrame, Pass.src, Pass.dst, Pass.next, machine,
    TilingSideTM.config, TM2.step, TM2.stepAux, Function.update, List.replicate_succ] <;>
    funext k <;> cases k with
      | legal k =>
        cases k with
        | inl j => cases j with | word b => cases b <;> rfl | _ => rfl
        | inr j => cases j with | bits b | count b => cases b <;> rfl | _ => rfl
      | arithmetic k => cases k <;> rfl
      | _ => rfl)

private theorem move_step (p : Pass) (s : Tapes) (b : Bool) (xs dst : List Bool) :
    step (ready (.move p) (moveTapes (b :: xs) dst s p)) =
      some (ready (.move p) (moveTapes xs (b :: dst) s p)) := by cases p <;> link_step

private theorem move_stop (p : Pass) (s : Tapes) (dst : List Bool) :
    step (ready (.move p) (moveTapes [] dst s p)) = some (ready p.next (moveTapes [] dst s p)) := by
  cases p <;> link_step

private theorem move_loop (p : Pass) (s : Tapes) (xs dst : List Bool) :
    RunsIn (ready (.move p) (moveTapes xs dst s p))
      (ready p.next (moveTapes [] (xs.reverse ++ dst) s p)) (xs.length + 1) := by
  induction xs generalizing dst with
  | nil => exact one (move_stop p s dst)
  | cons b xs ih =>
    have h := thenRun (one (move_step p s b xs dst)) (ih (b :: dst))
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (xs.length + 1)] using h

private def moved (p : Pass) (s : Tapes) : Tapes :=
  moveTapes [] ((source s p).reverse ++ destination s p) s p

private theorem move_actual (p : Pass) (s : Tapes) :
    RunsIn (ready (.move p) s) (ready p.next (moved p s)) ((source s p).length + 1) := by
  have h := move_loop p s (source s p) (destination s p)
  cases p <;> simpa [moved, moveTapes, source, destination] using h

private theorem read_at_source (p : Pass) (s : Tapes) : source (moved p s) p = [] := by
  cases p <;> simp [source, destination, moved, moveTapes]

private theorem read_at_destination (p : Pass) (s : Tapes) :
    destination (moved p s) p = (source s p).reverse ++ destination s p := by
  cases p <;> simp [source, destination, moved, moveTapes]

private theorem read_at_other (p : Pass) (s : Tapes) (k : Stack) (h : k ≠ p.src ∧ k ≠ p.dst) :
    moved p s k = s k := by
  cases p <;> simp_all [moved, moveTapes, Pass.src, Pass.dst, Function.update_of_ne]

private theorem enter_step (raw : List Bool) (corner : Bool) :
    step (start raw corner) = some (ready (.move .input) (inputFrame raw corner)) := by
  unfold start initList
  link_step

private theorem load_arith (raw : List Bool) (corner : Bool) :
    RunsIn (start raw corner)
      (StackPhaseLink.image arithmeticPhase (inputFrame [] corner) (initList TilingSideTM.machine raw))
      (2 * (raw.length + 1) + 2) := by
  let f := inputFrame raw corner
  let a := moved .input f
  let b := moved .inputReverse a
  have x := move_actual .input f
  have y := move_actual .inputReverse a
  have hl : (source a .inputReverse).length = raw.length := by
    change (destination (moved .input f) .input).length = _
    rw [read_at_destination]
    simp [f, source, destination, inputFrame]
  rw [hl] at y
  have after : step (ready .enterArithmetic b) =
      some (StackPhaseLink.image arithmeticPhase (inputFrame [] corner) (initList TilingSideTM.machine raw)) := by
    have hi := image_arith (inputFrame [] corner) (initList TilingSideTM.machine raw)
    rw [hi]
    simp only [step, ready, instructions, TM2.step, TM2.stepAux]
    unfold initList TilingSideTM.machine
    congr 2
    funext k
    cases k with
    | legal j =>
      cases j with
      | inl j => cases j <;> rfl
      | inr _ => rfl
    | arithmetic j => cases j <;> simp [a, b, f, moved, moveTapes, source, destination, mergeArith, inputFrame]
    | _ => rfl
  have h := thenRun (one (enter_step raw corner)) (thenRun x (thenRun y (one after)))
  have clock : 1 + (raw.length + 1 + (raw.length + 1 + 1)) = 2 * (raw.length + 1) + 2 := by omega
  simpa only [f, source, inputFrame, clock] using h

private def arithmeticTapes (raw : List Bool) (corner : Bool) : Tapes :=
  mergeArith (inputFrame [] corner) (TilingSideTM.final raw)

private def copiedBounds (raw : List Bool) (corner : Bool) : Tapes :=
  moved .previousReverse (moved .previous (moved .side (arithmeticTapes raw corner)))

private theorem calculate_side (raw : List Bool) (corner : Bool) :
    RunsIn (StackPhaseLink.image arithmeticPhase (inputFrame [] corner) (initList TilingSideTM.machine raw))
      (ready (.move .side) (arithmeticTapes raw corner)) (TilingSideTM.timeBound raw.length + 1) := by
  have injective : Function.Injective arithmeticPhase.slot := by intro a b h; cases h; rfl
  have calculate := StackPhaseLink.embed_run arithmeticPhase injective (fun _ => rfl)
    (inputFrame [] corner) TilingSideTM.instructions instructions (fun _ => rfl) (TilingSideTM.run_arithmetic raw).1
  have h := image_arith (inputFrame [] corner) (TilingSideTM.final raw)
  rw [h] at calculate
  have resume : step ⟨some .afterArithmetic, .inl TilingSideTM.clear, arithmeticTapes raw corner⟩ =
      some (ready (.move .side) (arithmeticTapes raw corner)) := rfl
  exact thenRun calculate (one resume)

private theorem bound_copies (raw : List Bool) (corner : Bool) :
    RunsIn (ready (.move .side) (arithmeticTapes raw corner))
      (ready .widthFirst (copiedBounds raw corner)) (3 * ((readNat raw).size + 1)) := by
  let s := arithmeticTapes raw corner
  let s₁ := moved .side s
  let s₂ := moved .previous s₁
  have a := move_actual .side s
  have b := move_actual .previous s₁
  have c := move_actual .previousReverse s₂
  have ha : (source s .side).length = (readNat raw).size := by
    simp [s, arithmeticTapes, source, mergeArith, TilingSideTM.final, TilingSideTM.config]
  have hb : (source s₁ .previous).length = (readNat raw).size := by
    change (moved .side s (.arithmetic .predecessor)).length = _
    rw [read_at_other .side _ _ ⟨by decide, by decide⟩]
    exact (TilingSideTM.predecessorWord_spec raw).2
  have hc : (source s₂ .previousReverse).length = (readNat raw).size := by
    change (destination (moved .previous s₁) .previous).length = _
    rw [read_at_destination]
    have hs : destination s₁ .previous = [] := rfl
    rw [hs, List.append_nil, List.length_reverse, hb]
  rw [ha] at a
  rw [hb] at b
  rw [hc] at c
  have h := thenRun a (thenRun b c)
  have time : (readNat raw).size + 1 + ((readNat raw).size + 1 + ((readNat raw).size + 1)) =
      3 * ((readNat raw).size + 1) := by omega
  simpa only [s, s₁, s₂, copiedBounds, Pass.next, time] using h

private def withWidth (s : Tapes) (unread : List Bool) (width : List Unit) (bits : List Bool) : Tapes :=
  Function.update (Function.update (Function.update s (.arithmetic .width) unread)
    (.legal (.inl .width)) width) (.legal (.inl (.word .one))) bits

private theorem width_step {head : Bool} (s : Tapes) (b : Bool) (xs : List Bool) (width : List Unit) (bits : List Bool) :
    step (ready (if head then .widthFirst else .widthRest) (withWidth s (b :: xs) width bits)) =
      some (ready .widthRest (withWidth s xs (() :: width) (head :: bits))) := by
  cases head <;> unfold withWidth <;> link_step

private theorem width_stop {head : Bool} (s : Tapes) (width : List Unit) (bits : List Bool) :
    step (ready (if head then .widthFirst else .widthRest) (withWidth s [] width bits)) =
      some (ready (.legal .start) (withWidth s [] width bits)) := by
  cases head <;> unfold withWidth <;> link_step

private theorem width_rest (s : Tapes) (n : Nat) (width : List Unit) (bits : List Bool) :
    RunsIn (ready .widthRest (withWidth s (List.replicate n true) width bits))
      (ready (.legal .start) (withWidth s [] (List.replicate n () ++ width) (List.replicate n false ++ bits)))
      (n + 1) := by
  induction n generalizing width bits with
  | zero => exact one (width_stop (head := false) s width bits)
  | succ n ih =>
    have a := one (width_step (head := false) s true (List.replicate n true) width bits)
    have b := ih (() :: width) (false :: bits)
    have input : List.replicate (n + 1) true = true :: List.replicate n true := List.replicate_succ
    have units : List.replicate (n + 1) () = List.replicate n () ++ [()] := List.replicate_succ'
    have zeroes : List.replicate (n + 1) false = List.replicate n false ++ [false] := List.replicate_succ'
    simpa only [input, units, zeroes, List.append_assoc, List.singleton_append, Bool.false_eq_true,
      ↓reduceIte, Nat.add_comm 1 (n + 1)] using thenRun a b

private def oneBits : Nat → List Bool
  | 0 => []
  | n + 1 => List.replicate n false ++ [true]

private theorem width_run (s : Tapes) (w : Nat) :
    RunsIn (ready .widthFirst (withWidth s (List.replicate w true) [] []))
      (ready (.legal .start) (withWidth s [] (List.replicate w ()) (oneBits w))) (w + 1) := by
  cases w with
  | zero => exact one (width_stop (head := true) s [] [])
  | succ n =>
    have a := one (width_step (head := true) s true (List.replicate n true) [] [])
    have b := width_rest s n [()] [true]
    have input : List.replicate (n + 1) true = true :: List.replicate n true := List.replicate_succ
    have units : List.replicate (n + 1) () = List.replicate n () ++ [()] := List.replicate_succ'
    simpa only [oneBits, input, units, ↓reduceIte, Nat.add_comm 1 (n + 1)] using thenRun a b

private theorem load_legal (raw : List Bool) (corner : Bool) :
    RunsIn (ready .widthFirst (copiedBounds raw corner))
      (StackPhaseLink.image legalPhase (withWidth (copiedBounds raw corner) [] [] [])
        (TilingLegalTM.start (readNat raw).size (TilingLegalTM.arithmeticWords raw) corner))
      ((readNat raw).size + 1) := by
  have h := width_run (copiedBounds raw corner) (readNat raw).size
  have image := image_legal (withWidth (copiedBounds raw corner) [] [] [])
    (TilingLegalTM.start (readNat raw).size (TilingLegalTM.arithmeticWords raw) corner)
  rw [image]
  convert h using 1 <;> simp only [ready, TilingLegalTM.start, TilingLegalTM.ready, TilingLegalTM.config,
    Option.elim_some] <;>
    congr 1 <;> funext k <;>
    cases k with
    | legal k =>
      cases k with
      | inl j =>
        cases j with
        | word b =>
          cases b <;>
            simp [withWidth, mergeLegal, copiedBounds, moved, moveTapes, source, destination, arithmeticTapes,
              mergeArith, inputFrame, TilingLegalTM.arithmeticWords, TilingLegalTM.baseTapes,
              TilingLegalTM.controls, StackBlockLink.stores, oneBits] <;> rfl
        | _ => rfl
      | inr j => cases j with | bits b | count b => cases b <;> rfl | _ => rfl
    | arithmetic k => cases k <;> rfl
    | _ => rfl

private theorem end_step (s : Tapes) :
    step (ready .done s) = some (⟨none, .inr none, s⟩ : Cfg) := rfl

/-- From a corner flag and unprocessed binary side word, one finite TM2
performs the side arithmetic and emits the complete per-tile legal formula. -/
theorem run_from_raw (I : TilingInput) (tile : Fin I.tiles) (raw : List Bool) (h : readNat raw = I.side) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start raw (tile == I.corner)) (some c) (timeBound raw.length)) ∧
      machine.step c = none ∧ c.stk (.legal (.inl .output)) = TilingFormulaEncoding.legal I.grid tile ∧
      c.stk (.arithmetic .threshold) = encodeNat (2 * (I.side * I.side)) := by
  let corner := tile == I.corner
  let frame := withWidth (copiedBounds raw corner) [] [] []
  let words := TilingLegalTM.arithmeticWords raw
  have width (c : TilingLegalTM.Bound) : (words c).length = (readNat raw).size :=
    TilingLegalTM.arithmeticWords_width raw c
  obtain ⟨legal, _⟩ := TilingLegalTM.run_legal (readNat raw).size words corner width
  let last := TilingLegalTM.final (readNat raw).size words corner
  have inj : Function.Injective legalPhase.slot := by intro a b h; cases h; rfl
  have compile := StackPhaseLink.embed_run legalPhase inj (fun _ => rfl)
    frame TilingLegalTM.instructions instructions (fun _ => rfl) (show Nonempty (EvalsToInTime
      TilingLegalTM.machine.step (TilingLegalTM.start (readNat raw).size words corner)
      (some last) (TilingLegalTM.timeBound (readNat raw).size)) from legal)
  rw [image_legal frame last] at compile
  change RunsIn _ (ready .done (mergeLegal frame last)) _ at compile
  have run := thenRun (load_arith raw corner) (thenRun (calculate_side raw corner)
    (thenRun (bound_copies raw corner) (thenRun (load_legal raw corner) (thenRun compile (one (end_step _))))))
  have len := BinaryWord.trim_length raw
  rw [BinaryWord.trim_eq_encode, encodeNat_length] at len
  have hclock : TilingLegalTM.timeBound (readNat raw).size ≤ 2000 * (raw.length + 1)^3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  refine ⟨_, widen run ?_, rfl, ?_, ?_⟩
  · unfold timeBound TilingSideTM.timeBound
    nlinarith only [len, hclock, Nat.zero_le (raw.length ^ 2), Nat.zero_le (raw.length ^ 3)]
  · change TilingLegalTM.result (readNat raw).size words corner = TilingFormulaEncoding.legal I.grid tile
    have w : (readNat raw).size = I.side.size := congrArg Nat.size h
    rw [w]
    exact TilingLegalTM.result_eq_legal I.grid tile words
      (by simpa only [w] using width)
      (by dsimp only [words]; rw [TilingLegalTM.arithmeticWords_side, h]; rfl)
      (by dsimp only [words]; rw [TilingLegalTM.arithmeticWords_previous, h]; rfl)
      (fun hp => TilingLegalTM.arithmeticWords_one raw (by rwa [w]))
  · change encodeNat (2 * (readNat raw * readNat raw)) = _
    rw [h]

end NPOracle.GridTiling.TilingLegalCompilerTM
