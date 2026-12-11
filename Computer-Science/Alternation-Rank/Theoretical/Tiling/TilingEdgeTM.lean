import Theoretical.Tiling.TilingEdgeTMModel
import Theoretical.Tiling.TilingParityTM

namespace NPOracle.GridTiling.TilingEdgeTM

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

private def emitted (s : TilingLegalTM.Tapes) (bits : List Bool) : TilingLegalTM.Tapes :=
  { s with reversed := bits.reverse ++ s.reversed }

private theorem emitted_append (s : TilingLegalTM.Tapes) (a b : List Bool) :
    emitted (emitted s a) b = emitted s (a ++ b) := by
  simp [emitted, List.reverse_append, List.append_assoc]

private theorem comparison_injective (e : Edge) (p : Part) :
    Function.Injective (comparisonPhase e p).slot := by intro a b h; cases h; rfl

private theorem image_comparison (e : Edge) (p : Part) (l : TilingLegalTM.Label)
    (s frame : TilingLegalTM.Tapes) :
    StackPhaseLink.image (comparisonPhase e p) (tapes frame []) (TilingLegalTM.ready l s) =
      ready (.compare e p l) s := by
  have h := StackPhaseLink.place_agrees (comparisonPhase e p) (comparison_injective e p)
    (tapes frame []) (tapes s []) (TilingLegalTM.ready l s).stk (fun _ => rfl) (fun k outside => by
      cases k with
      | legal k => exact False.elim (outside ⟨k, rfl⟩)
      | parity k => cases k <;> rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem compare_run (e : Edge) (p : Part) (s : TilingLegalTM.Tapes) (w : Nat)
    (h : s.width = List.replicate w ()) (hs : s.scratch = []) (hu : s.savedWidth = [])
    (len : ∀ k, (s.word k).length = w) :
    RunsIn (ready (.compare e p (.prepare (p.call e))) s)
      (ready (.next e p) (emitted s (comparison e p w s.word))) (200 * (w + 1) ^ 3 + 1) := by
  have a := StackPhaseLink.embed_run (comparisonPhase e p) (comparison_injective e p) (fun _ => rfl)
    (tapes s []) (TilingLegalTM.redirectComparison (p.call e) .halt) instructions (fun _ => rfl)
    (TilingLegalTM.run_redirected_comparison (p.call e) .halt s w h hs hu (len _))
  rw [image_comparison, image_comparison] at a
  have b (t : TilingLegalTM.Tapes) : step (ready (.compare e p (.after (p.call e))) t) =
      some (ready (.next e p) t) := by
    simp only [step, ready, config, TM2.step, instructions, TilingLegalTM.redirectComparison]
    rfl
  exact thenRun a (one (b _))

private theorem parity_injective (e : Edge) : Function.Injective (parityPhase e).slot := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

private theorem image_parity (e : Edge) (s : TilingLegalTM.Tapes) (out : List Bool)
    (l : Option TilingParityTM.Label) :
    StackPhaseLink.image (parityPhase e) (tapes s [])
      (TilingParityTM.config l { width := s.width, output := out }) =
    ready (l.elim (.drain e) (.parity e)) s out := by
  have h := StackPhaseLink.place_agrees (parityPhase e) (parity_injective e) (tapes s []) (tapes s out)
    (TilingParityTM.config l { width := s.width, output := out }).stk
    (fun k => by cases k <;> rfl) (fun k outside => by
      cases k with
      | legal k =>
        cases k with
        | inl k =>
          cases k with
          | width => exact False.elim (outside ⟨.width, rfl⟩)
          | _ => rfl
        | inr _ => rfl
      | parity k =>
        cases k with
        | output => exact False.elim (outside ⟨.output, rfl⟩)
        | _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem parity_run (e : Edge) (s : TilingLegalTM.Tapes) (w : Nat) (h : s.width = List.replicate w ()) :
    RunsIn (ready (.parity e (.start e.matching)) s)
      (ready (.drain e) s (parity w e.matching)) (TilingParityTM.timeBound w) := by
  have a := StackPhaseLink.embed_run (parityPhase e) (parity_injective e) (fun _ => rfl)
    (tapes s []) TilingParityTM.instructions instructions (fun _ => rfl) (TilingParityTM.run_parity w e.matching).1
  have hs : (TilingParityTM.start w e.matching) =
      TilingParityTM.config (some (.start e.matching)) { width := s.width } := by rw [h]; rfl
  have ht : (TilingParityTM.final w e.matching) =
      TilingParityTM.config none { width := s.width, output := parity w e.matching } := by rw [h]; rfl
  rw [hs, ht, image_parity, image_parity] at a
  exact a

local macro "edge_step" : tactic =>
  `(tactic| simp [step, ready, config, tapes, instructions, emit, jump, headers, Edge.negation,
    emitted, TilingLegalTM.ready, TilingLegalTM.config, TilingLegalTM.controls, StackBlockLink.stores,
    TilingLegalTM.negTag, TilingComparisonTM.pairHeader, TilingComparisonTM.andHeader,
    unary, List.replicate_succ, TM2.step, TM2.stepAux, Function.update] <;> funext k <;>
    cases k with
    | legal k =>
      cases k with
      | inl k => cases k with | word b => cases b <;> rfl | _ => rfl
      | inr k => cases k with | bits b | count b => cases b <;> rfl | _ => rfl
    | parity k => cases k <;> rfl)

private theorem head_step (e : Edge) (s : TilingLegalTM.Tapes) :
    step (ready (.head e) s) =
      some (ready (.compare e .row (.prepare .rowInside)) (emitted s headers)) := by edge_step

private theorem row_step (e : Edge) (s : TilingLegalTM.Tapes) :
    step (ready (.next e .row) s) = some (ready (.compare e .column (.prepare .colInside)) s) := rfl

private theorem column_step (e : Edge) (s : TilingLegalTM.Tapes) :
    step (ready (.next e .column) s) =
      some (ready (.parity e (.start e.matching)) (emitted s (TilingComparisonTM.pairHeader ++ e.negation))) := by
  rcases e with ⟨m, direction⟩
  cases direction <;> edge_step

private theorem boundary_step (e : Edge) (s : TilingLegalTM.Tapes) :
    step (ready (.next e .boundary) s) = some (ready .finish s) := rfl

private theorem drain_bit (e : Edge) (s : TilingLegalTM.Tapes) (b : Bool) (out : List Bool) :
    step (ready (.drain e) s (b :: out)) =
      some (ready (.drain e) { s with reversed := b :: s.reversed } out) := by edge_step

private theorem drain_end (e : Edge) (s : TilingLegalTM.Tapes) :
    step (ready (.drain e) s) =
      some (ready (.compare e .boundary (.prepare (Part.boundary.call e))) (emitted s e.negation)) := by
  rcases e with ⟨m, direction⟩
  cases direction <;> edge_step

private theorem drain_run (e : Edge) (s : TilingLegalTM.Tapes) (out : List Bool) :
    RunsIn (ready (.drain e) s out)
      (ready (.compare e .boundary (.prepare (Part.boundary.call e))) (emitted s (out ++ e.negation)))
      (out.length + 1) := by
  induction out generalizing s with
  | nil => exact one (drain_end e s)
  | cons b out ih =>
    have h := thenRun (one (drain_bit e s b out)) (ih { s with reversed := b :: s.reversed })
    simpa only [emitted, List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.nil_append, List.length_cons, Nat.add_comm 1 (out.length + 1)] using h

private theorem finish_bit (s : TilingLegalTM.Tapes) (b : Bool) (xs out : List Bool) :
    step (ready .finish { s with reversed := b :: xs, output := out }) =
      some (ready .finish { s with reversed := xs, output := b :: out }) := by edge_step

private theorem finish_end (s : TilingLegalTM.Tapes) :
    step (ready .finish { s with reversed := [] }) = some (config none { s with reversed := [] }) := by edge_step

private theorem finish_run (s : TilingLegalTM.Tapes) (xs out : List Bool) :
    RunsIn (ready .finish { s with reversed := xs, output := out })
      (config none { s with reversed := [], output := xs.reverse ++ out }) (xs.length + 1) := by
  induction xs generalizing out with
  | nil => exact one (finish_end { s with output := out })
  | cons b xs ih =>
    have h := thenRun (one (finish_bit s b xs out)) (ih (b :: out))
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.add_comm 1 (xs.length + 1)] using h

theorem result_length (e : Edge) (w : Nat) (words : TilingLegalTM.Bound → List Bool)
    (h : ∀ k, (words k).length = w) :
    (result e w words).length ≤ 30 + 40 * (w + 1) + 3 * (w + 4 + 50 * w * (w + 1)^2) := by
  have len (p : Part) := TilingLegalTM.call_length (p.call e) w (words (p.call e).bound) (h (p.call e).bound)
  have row := len .row
  have col := len .column
  have edge := len .boundary
  have par := TilingParityTM.parity_length w e.matching
  have tag : e.negation.length ≤ 3 := by unfold Edge.negation; split <;> decide
  unfold result comparison headers
  simp [TilingComparisonTM.pairHeader, TilingComparisonTM.andHeader, unary]
  omega

/-- Three comparisons and the parity predicate run on the same finite machine.
The compiler preserves all three bound words and emits its edge formula in
cubic time in the coordinate width. -/
theorem run_edge (e : Edge) (w : Nat) (words : TilingLegalTM.Bound → List Bool)
    (h : ∀ k, (words k).length = w) :
    Nonempty (EvalsToInTime machine.step (start e w words) (some (final e w words)) (timeBound w)) ∧
      machine.step (final e w words) = none := by
  let s := TilingLegalTM.baseTapes w words false
  let s₀ := emitted s headers
  let s₁ := emitted s₀ (comparison e .row w words)
  let s₂ := emitted s₁ (comparison e .column w words)
  let s₃ := emitted s₂ (TilingComparisonTM.pairHeader ++ e.negation)
  let s₄ := emitted s₃ (parity w e.matching ++ e.negation)
  let s₅ := emitted s₄ (comparison e .boundary w words)
  have a := one (head_step e s)
  have b := compare_run e .row s₀ w rfl rfl rfl h
  have c := one (row_step e s₁)
  have d := compare_run e .column s₁ w rfl rfl rfl h
  have f := one (column_step e s₂)
  have g := parity_run e s₃ w rfl
  have i := drain_run e s₃ (parity w e.matching)
  have j := compare_run e .boundary s₄ w rfl rfl rfl h
  have k := one (boundary_step e s₅)
  have run := thenRun a (thenRun b (thenRun c (thenRun d (thenRun f (thenRun g (thenRun i (thenRun j k)))))))
  have arranged : ready .finish s₅ = ready .finish { s with reversed := (result e w words).reverse } := by
    simp only [s₅, s₄, s₃, s₂, s₁, s₀, emitted_append]
    simp [emitted, s, TilingLegalTM.baseTapes, result, List.append_assoc]
  change RunsIn (start e w words) (ready .finish s₅) _ at run
  rw [arranged] at run
  have out := finish_run s (result e w words).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at out
  refine ⟨widen (thenRun run out) ?_, rfl⟩
  unfold timeBound TilingParityTM.timeBound
  nlinarith only [result_length e w words h, TilingParityTM.parity_length w e.matching,
    Nat.zero_le (w ^ 2), Nat.zero_le (w ^ 3)]

private theorem both_bytes (p q : List Bool) : both p q = TilingComparisonTM.pairHeader ++ p ++ q := by
  simp [both, all, TilingComparisonTM.pairHeader, TilingComparisonTM.andHeader,
    List.finRange_succ, List.append_assoc]

/-- The output uses the original prefix encoding for either endpoint
predicate, including the zero-coordinate-width case. -/
theorem result_eq_edge {w d : Nat} (T : Instance w d) (e : Edge)
    (words : TilingLegalTM.Bound → List Bool) (h : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    result e w words = if e.incoming then incoming T e.matching else outgoing T e.matching := by
  have enc (p : Part) := TilingLegalTM.call_encoding (p.call e) w words T.side h hs hp hone
  have row := enc .row
  have col := enc .column
  have edge := enc .boundary
  rcases e with ⟨⟨axis, phase⟩, direction⟩
  cases axis <;> cases direction <;>
    simp [Part.call, TilingLegalTM.Call.bound, TilingLegalTM.Call.column] at row col edge <;>
    simp [result, comparison, Part.call, TilingLegalTM.Call.bound, row, col, edge,
      headers, Edge.negation, TilingFormulaEncoding.incoming, TilingFormulaEncoding.outgoing,
      TilingFormulaEncoding.inside, axisBase, both_bytes, neg, TilingLegalTM.negTag, List.append_assoc]

end NPOracle.GridTiling.TilingEdgeTM
