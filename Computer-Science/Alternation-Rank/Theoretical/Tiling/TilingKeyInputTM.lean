import Theoretical.Tiling.TilingKeyInputTMModel
import Theoretical.Tiling.TilingKeyAddressTM

namespace NPOracle.GridTiling.TilingKeyInputTM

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

private theorem widen {x y : Cfg} {p q : Nat} (a : RunsIn x y p) (b : p ≤ q) : RunsIn x y q := by
  obtain ⟨a⟩ := a
  exact ⟨⟨a.toEvalsTo, a.steps_le_m.trans b⟩⟩

private def widthData (col : Bool) (n : Nat) (p : Prepared) : Prepared :=
  { p with
    width := []
    saved := List.replicate n () ++ p.saved
    word := List.replicate n false ++ p.word
    base := List.replicate (if col then n else 0) () ++ p.base
    wire := List.replicate (if col then n else 0) () ++ p.wire }

local macro "input_step" : tactic =>
  `(tactic| simp [step, ready, instructions, jump, readUnit, width, word, base, wire, cut, tapes,
    List.replicate_succ, TM2.step, TM2.stepAux, Function.update] <;> funext k <;>
    cases k with
    | key k =>
      cases k with
      | edge k =>
        cases k with
        | legal j =>
          cases j with
          | inl j => cases j <;> rfl
          | inr _ => rfl
        | _ => rfl
      | previous k =>
        cases k with
        | borrow j | atom j => cases j <;> rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl)

private theorem width_bit (c : TilingKeyAddressTM.Cfg) (p : Prepared) (m : Matching) (col : Bool) (n : Nat) :
    step (ready (.copyWidth m col) c { p with width := List.replicate (n+1) () }) =
      some (ready (.copyWidth m col) c { p with
        width := List.replicate n ()
        saved := () :: p.saved
        word := false :: p.word
        base := if col then () :: p.base else p.base
        wire := if col then () :: p.wire else p.wire }) := by cases col <;> input_step

private theorem width_end (c : TilingKeyAddressTM.Cfg) (p : Prepared) (m : Matching) (col : Bool) :
    step (ready (.copyWidth m col) c { p with width := [] }) =
      some (ready (.restoreWidth m col) c { p with width := [] }) := by cases col <;> input_step

private theorem width_run (c : TilingKeyAddressTM.Cfg) (p : Prepared) (m : Matching) (col : Bool) (n : Nat) :
    RunsIn (ready (.copyWidth m col) c { p with width := List.replicate n () })
      (ready (.restoreWidth m col) c (widthData col n p)) (n+1) := by
  induction n generalizing p with
  | zero => cases col <;> exact one (width_end c p m _)
  | succ n ih =>
    have a := one (width_bit c p m col n)
    have b := ih { p with
      saved := () :: p.saved
      word := false :: p.word
      base := if col then () :: p.base else p.base
      wire := if col then () :: p.wire else p.wire }
    have h := thenRun a b
    cases col <;> simpa only [widthData, List.replicate_succ', List.append_assoc, List.singleton_append,
      Bool.false_eq_true, ite_false, ite_true, Nat.add_comm 1 (n+1)] using h

private theorem width_restore_bit (c : TilingKeyAddressTM.Cfg) (p : Prepared) (m : Matching) (col : Bool) (n : Nat) :
    step (ready (.restoreWidth m col) c { p with saved := List.replicate (n+1) () }) =
      some (ready (.restoreWidth m col) c { p with saved := List.replicate n (), width := () :: p.width }) := by
  input_step

private theorem width_restore_end (c : TilingKeyAddressTM.Cfg) (p : Prepared) (m : Matching) (col : Bool) :
    step (ready (.restoreWidth m col) c { p with saved := [] }) =
      some (ready (.copyPosition m col) c { p with saved := [] }) := by input_step

private theorem width_restore_run (c : TilingKeyAddressTM.Cfg) (p : Prepared) (m : Matching) (col : Bool) (n : Nat) :
    RunsIn (ready (.restoreWidth m col) c { p with saved := List.replicate n () })
      (ready (.copyPosition m col) c { p with saved := [], width := List.replicate n () ++ p.width }) (n+1) := by
  induction n generalizing p with
  | zero => exact one (width_restore_end c p m col)
  | succ n ih =>
    have h := thenRun (one (width_restore_bit c p m col n)) (ih { p with width := () :: p.width })
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append, Nat.add_comm 1 (n+1)] using h

private def positionData (n : Nat) (p : Prepared) : Prepared :=
  { p with
    position := []
    saved := List.replicate n () ++ p.saved
    cut := List.replicate n () ++ p.cut
    wire := List.replicate n () ++ p.wire }

private theorem position_bit (c : TilingKeyAddressTM.Cfg) (p : Prepared) (m : Matching) (col : Bool) (n : Nat) :
    step (ready (.copyPosition m col) c { p with position := List.replicate (n+1) () }) =
      some (ready (.copyPosition m col) c { p with
        position := List.replicate n ()
        saved := () :: p.saved
        cut := () :: p.cut
        wire := () :: p.wire }) := by input_step

private theorem position_end (c : TilingKeyAddressTM.Cfg) (p : Prepared) (m : Matching) (col : Bool) :
    step (ready (.copyPosition m col) c { p with position := [] }) =
      some (ready (.restorePosition m col) c { p with position := [] }) := by input_step

private theorem position_run (c : TilingKeyAddressTM.Cfg) (p : Prepared) (m : Matching) (col : Bool) (n : Nat) :
    RunsIn (ready (.copyPosition m col) c { p with position := List.replicate n () })
      (ready (.restorePosition m col) c (positionData n p)) (n+1) := by
  induction n generalizing p with
  | zero => exact one (position_end c p m col)
  | succ n ih =>
    have a := one (position_bit c p m col n)
    have b := ih { p with saved := () :: p.saved, cut := () :: p.cut, wire := () :: p.wire }
    simpa only [positionData, List.replicate_succ', List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (n+1)] using thenRun a b

private def keyEntry (m : Matching) (col : Bool) (c : TilingKeyAddressTM.Cfg) (p : Prepared) : Cfg :=
  ⟨some (.key (.edge (TilingKeyAddressTM.affected m col) (.head ⟨m, true⟩))), .inl (.inr (.inl none)), tapes c p⟩

private theorem position_restore_bit (c : TilingKeyAddressTM.Cfg) (p : Prepared) (m : Matching) (col : Bool) (n : Nat) :
    step (ready (.restorePosition m col) c { p with saved := List.replicate (n+1) () }) =
      some (ready (.restorePosition m col) c { p with saved := List.replicate n (), position := () :: p.position }) := by
  input_step

private theorem position_restore_end (c : TilingKeyAddressTM.Cfg) (p : Prepared) (m : Matching) (col : Bool) :
    step (ready (.restorePosition m col) c { p with saved := [] }) =
      some (keyEntry m col c { p with saved := [], cut := () :: p.cut }) := by unfold keyEntry; input_step

private theorem position_restore_run (c : TilingKeyAddressTM.Cfg) (p : Prepared) (m : Matching) (col : Bool) (n : Nat) :
    RunsIn (ready (.restorePosition m col) c { p with saved := List.replicate n () })
      (keyEntry m col c { p with saved := [], position := List.replicate n () ++ p.position, cut := () :: p.cut })
      (n+1) := by
  induction n generalizing p with
  | zero => exact one (position_restore_end c p m col)
  | succ n ih =>
    have h := thenRun (one (position_restore_bit c p m col n)) (ih { p with position := () :: p.position })
    simpa only [List.replicate_succ', List.append_assoc, List.singleton_append, Nat.add_comm 1 (n+1)] using h

private theorem phase_injective : Function.Injective phase.slot := by intro x y h; cases h; rfl

private theorem image_key (c prior : TilingKeyAddressTM.Cfg) (position : List Unit) :
    StackPhaseLink.image phase (frame prior position []) c =
      ⟨some (c.l.elim .done Label.key), .inl c.var, frame c position []⟩ := by
  have h := StackPhaseLink.place_agrees phase phase_injective (frame prior position []) (frame c position [])
    c.stk (fun _ => rfl) (fun k missing => by
      cases k with
      | key k => exact False.elim (missing ⟨k, rfl⟩)
      | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def prepared {w : Nat} (col : Bool) (pos : Fin w) : Prepared :=
  ⟨List.replicate w (), List.replicate pos.val (), [], List.replicate w false,
    List.replicate (TilingKeyAddressTM.indexBase w col) (), List.replicate (pos.val+1) (),
    List.replicate (TilingKeyAddressTM.indexBase w col + pos.val) ()⟩

private theorem prepared_tapes {w : Nat} (m : Matching) (col : Bool) (pos : Fin w)
    (words : TilingLegalTM.Bound → List Bool) :
    tapes (initialKey (w := w) m col words) (prepared col pos) =
      frame (TilingKeyAddressTM.start m col pos words) (List.replicate pos.val ()) [] := by
  funext k
  cases k with
  | key k =>
    cases k with
    | edge k =>
      cases k with
      | legal k => cases k with | inl k => cases k <;> rfl | _ => rfl
      | _ => rfl
    | previous k =>
      cases k with
      | borrow k =>
        cases k with
        | bound =>
          change List.replicate w false = List.ofFn (fun _ : Fin w => false)
          rw [List.ofFn_const]
        | _ => rfl
      | atom k => cases k <;> rfl
      | splice k => cases k <;> rfl
    | splice k => cases k <;> rfl
  | _ => rfl

private theorem load_key {w : Nat} (m : Matching) (col : Bool) (pos : Fin w)
    (words : TilingLegalTM.Bound → List Bool) :
    RunsIn (start m col pos words)
      ⟨some (.key (.edge (TilingKeyAddressTM.affected m col) (.head ⟨m, true⟩))), .inl (.inr (.inl none)),
        frame (TilingKeyAddressTM.start m col pos words) (List.replicate pos.val ()) []⟩
      (4*(w+1)) := by
  let c := initialKey (w := w) m col words
  let p₀ : Prepared := ⟨List.replicate w (), List.replicate pos.val (), [], [], [], [], []⟩
  let p₁ : Prepared := widthData col w p₀
  let p₂ : Prepared := { p₁ with width := List.replicate w (), saved := [] }
  let p₃ : Prepared := positionData pos.val p₂
  have a := width_run c p₀ m col w
  have b := width_restore_run c p₁ m col w
  have d := position_run c p₂ m col pos.val
  have e := position_restore_run c p₃ m col pos.val
  have b₀ : { p₁ with saved := List.replicate w () } = p₁ := by simp [p₁, p₀, widthData]
  have b₁ : { p₁ with saved := [], width := List.replicate w () ++ p₁.width } = p₂ := by
    simp [p₂, p₁, p₀, widthData]
  have e₀ : { p₃ with saved := List.replicate pos.val () } = p₃ := by simp [p₃, p₂, positionData]
  have e₁ : { p₃ with saved := [], position := List.replicate pos.val () ++ p₃.position, cut := () :: p₃.cut } =
      prepared col pos := by
    have wire_count : List.replicate pos.val () ++ List.replicate (TilingKeyAddressTM.indexBase w col) () =
        List.replicate (TilingKeyAddressTM.indexBase w col+pos.val) () := by
      rw [List.replicate_append_replicate, Nat.add_comm]
    simp only [p₃, p₂, p₁, p₀, prepared, positionData, widthData, List.append_nil, List.replicate_succ]
    congr 1
  rw [b₀, b₁] at b
  rw [e₀, e₁] at e
  have h := thenRun a (thenRun b (thenRun d e))
  unfold keyEntry at h
  rw [show tapes c (prepared col pos) = _ from prepared_tapes m col pos words] at h
  exact widen h (by have fit := pos.isLt; omega)

/-- The coordinate counter is preserved. The machine computes
the borrow cut and both starting wire indices before compiling the key bit. -/
theorem run_from_counters {w : Nat} (m : Matching) (col : Bool) (pos : Fin w)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start m col pos words) (some last) (timeBound w)) ∧
      machine.step last = none ∧ last.stk (.key (.splice .output)) = TilingKeyAddressTM.result m col pos words ∧
      last.stk .position = List.replicate pos.val () := by
  let j := TilingKeyAddressTM.start m col pos words
  let cursor := List.replicate pos.val ()
  obtain ⟨c, run, halt, out⟩ := TilingKeyAddressTM.run_key_address m col pos words hlen
  change TilingKeyAddressTM.Cfg at c
  have stop : c.l = none := by
    obtain ⟨l, r, t⟩ := c
    cases l with | none => rfl | some l => cases halt
  have a := StackPhaseLink.embed_run phase phase_injective (fun _ => rfl)
    (frame j cursor []) TilingKeyAddressTM.instructions instructions (fun _ => rfl) run
  rw [image_key, image_key, stop] at a
  have done : step ⟨some .done, .inl c.var, frame c cursor []⟩ = some ⟨none, .inl c.var, frame c cursor []⟩ := rfl
  refine ⟨_, widen (thenRun (load_key m col pos words) (thenRun a (one done))) ?_, rfl, out, rfl⟩
  unfold timeBound
  omega

theorem run_encoded_key_from_counters {w d : Nat} (T : Instance w d) (m : Matching) (col : Bool) (pos : Fin w)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start m col pos words) (some last) (timeBound w)) ∧
      machine.step last = none ∧
      last.stk (.key (.splice .output)) = TilingFormulaEncoding.keyAddress T m (TilingKeyAddressTM.address col pos) := by
  obtain ⟨last, run, stop, out, _⟩ := run_from_counters m col pos words hlen
  exact ⟨last, run, stop, out.trans (TilingKeyAddressTM.result_eq_key_address T m col pos words hlen hs hp hone)⟩

end NPOracle.GridTiling.TilingKeyInputTM
