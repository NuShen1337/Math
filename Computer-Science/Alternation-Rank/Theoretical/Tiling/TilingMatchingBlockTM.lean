import Theoretical.Tiling.TilingMatchingBlockTMModel
import Theoretical.Tiling.TilingMatchingChecksTM
import Theoretical.Tiling.TilingEdgeTM

namespace NPOracle.GridTiling.TilingMatchingBlockTM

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

private theorem edge_injective (m : Matching) (inc : Bool) : Function.Injective (edgePhase m inc).slot := by
  intro a b h
  cases h
  rfl

private theorem image_edge (m : Matching) (inc : Bool) (e : Bool → TilingEdgeTM.Cfg)
    (a : TilingEdgeTM.Cfg) (s : TilingMatchingChecksTM.Cfg) :
    StackPhaseLink.image (edgePhase m inc) (tapes e s) a =
      ⟨some (a.l.elim (.afterEdge m inc) (.edge m inc)), .inl a.var, tapes (Function.update e inc a) s⟩ := by
  have h := StackPhaseLink.place_agrees (edgePhase m inc) (edge_injective m inc) (tapes e s)
    (tapes (Function.update e inc a) s) a.stk (fun k => by
      simp only [edgePhase, tapes, Function.update_self]
      rfl) (fun k missing => by
      cases k with
      | edge dir k =>
        have neq : dir ≠ inc := fun eq => missing ⟨k, by rw [eq]; rfl⟩
        simp [tapes, Function.update_of_ne neq]
      | checks _ => rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def mergeChecks (e : Bool → TilingEdgeTM.Cfg) (s : TilingMatchingChecksTM.Cfg) : Tapes
  | .edge inc (.legal (.inl .output)) => s.stk (.stream (.predicate inc))
  | k => tapes e s k

private theorem checks_injective : Function.Injective checksPhase.slot := by
  intro x y h
  cases x <;> cases y <;> try cases h <;> try rfl
  all_goals rename_i k l; cases k <;> cases l <;> cases h <;> rfl

private theorem image_checks (e : Bool → TilingEdgeTM.Cfg) (s prior : TilingMatchingChecksTM.Cfg) :
    StackPhaseLink.image checksPhase (tapes e prior) s =
      ⟨some (s.l.elim .done Label.checks), .inr s.var, mergeChecks e s⟩ := by
  have h := StackPhaseLink.place_agrees checksPhase checks_injective (tapes e prior) (mergeChecks e s)
    s.stk (fun k => by cases k with | stream k => cases k <;> rfl | _ => rfl)
    (fun k missing => by
      cases k with
      | edge inc k =>
        cases k with
        | legal k =>
          cases k with
          | inl k =>
            cases k with
            | output => exact False.elim (missing ⟨.stream (.predicate inc), rfl⟩)
            | _ => rfl
          | _ => rfl
        | _ => rfl
      | checks k =>
        cases k with
        | schedule k => exact False.elim (missing ⟨.schedule k, rfl⟩)
        | stream k =>
          cases k with
          | predicate _ => rfl
          | tests => exact False.elim (missing ⟨.stream .tests, rfl⟩)
          | pattern => exact False.elim (missing ⟨.stream .pattern, rfl⟩)
          | savedWord => exact False.elim (missing ⟨.stream .savedWord, rfl⟩)
          | index => exact False.elim (missing ⟨.stream .index, rfl⟩)
          | savedIndex => exact False.elim (missing ⟨.stream .savedIndex, rfl⟩)
          | reversed => exact False.elim (missing ⟨.stream .reversed, rfl⟩)
          | output => exact False.elim (missing ⟨.stream .output, rfl⟩))
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem checks_clock (w d i incoming outgoing : Nat) (hi : incoming ≤ edgeLength w)
    (ho : outgoing ≤ edgeLength w) :
    TilingMatchingChecksTM.timeBound d i incoming outgoing ≤
      TilingMatchingChecksTM.timeBound d i (edgeLength w) (edgeLength w) := by
  unfold TilingMatchingChecksTM.timeBound
  refine Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _) _
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-- For a matching and tile, compile both endpoint predicates, read the
explicit rule table, and emit the whole consecutive block of check tests on
one finite machine. -/
theorem run_matching_block {w d : Nat} (T : Instance w d) (m : Matching) (tile : Fin d) (tail : List Bool)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start T m tile tail words) (some last) (timeBound w d m)) ∧
      machine.step last = none ∧
      last.stk (.checks (.stream .output)) =
        (List.finRange (d*d)).flatMap (fun j => TilingFormulaEncoding.checkTests T tile
          (TilingCheckStreamTM.pairSlot w d m j)) ∧
      last.stk (.checks (.schedule (.pair .rules))) = tail := by
  let e₀ := edgeStart m w words
  let edgeFinal (inc : Bool) := TilingEdgeTM.final ⟨m, inc⟩ w words
  let e₁ := Function.update e₀ false (edgeFinal false)
  let e₂ := Function.update e₁ true (edgeFinal true)
  let i := TilingCheckStreamTM.firstWire w d m
  let preds (inc : Bool) := TilingEdgeTM.result ⟨m, inc⟩ w words
  let s₀ := TilingMatchingChecksTM.start T m tile tail (fun _ => []) i
  let s := TilingMatchingChecksTM.start T m tile tail preds i
  have a := StackPhaseLink.embed_run (edgePhase m false) (edge_injective m false) (fun _ => rfl)
    (tapes e₀ s₀) TilingEdgeTM.instructions instructions (fun _ => rfl)
    (TilingEdgeTM.run_edge ⟨m, false⟩ w words hlen).1
  rw [image_edge, image_edge] at a
  change RunsIn ⟨some (.edge m false (.head ⟨m, false⟩)), .inl none,
    tapes (Function.update e₀ false (e₀ false)) s₀⟩ ⟨some (.afterEdge m false), .inl none, tapes e₁ s₀⟩ _ at a
  rw [Function.update_eq_self] at a
  have b : step ⟨some (.afterEdge m false), .inl none, tapes e₁ s₀⟩ =
      some ⟨some (.edge m true (.head ⟨m, true⟩)), .inl none, tapes e₁ s₀⟩ := rfl
  have c := StackPhaseLink.embed_run (edgePhase m true) (edge_injective m true) (fun _ => rfl)
    (tapes e₁ s₀) TilingEdgeTM.instructions instructions (fun _ => rfl)
    (TilingEdgeTM.run_edge ⟨m, true⟩ w words hlen).1
  rw [image_edge, image_edge] at c
  change RunsIn ⟨some (.edge m true (.head ⟨m, true⟩)), .inl none,
    tapes (Function.update e₁ true (e₁ true)) s₀⟩ ⟨some (.afterEdge m true), .inl none, tapes e₂ s₀⟩ _ at c
  rw [Function.update_eq_self] at c
  have layout : tapes e₂ s₀ = mergeChecks e₂ s := by
    funext k
    cases k with
    | edge inc k =>
      cases k with
      | legal k =>
        cases k with
        | inl k => cases k with | output => cases inc <;> rfl | _ => rfl
        | _ => rfl
      | _ => rfl
    | checks k =>
      cases k with
      | stream k => cases k <;> rfl
      | _ => rfl
  have startChecks : step ⟨some (.afterEdge m true), .inl none, tapes e₂ s₀⟩ =
      some ⟨some (.checks (.schedule (.flags (.emit .after)))), .inr (.inl (.inl false)), mergeChecks e₂ s⟩ := by
    rw [layout]
    rfl
  obtain ⟨last, run, halt, output, suffix, _⟩ := TilingMatchingChecksTM.run_matching_checks T m tile tail preds i
  change TilingMatchingChecksTM.Cfg at last
  have stop : last.l = none := by
    obtain ⟨l, r, t⟩ := last
    cases l with
    | none => rfl
    | some l => cases halt
  have f := StackPhaseLink.embed_run checksPhase checks_injective (fun _ => rfl)
    (tapes e₂ s₀) TilingMatchingChecksTM.instructions instructions (fun _ => rfl) run
  rw [image_checks, image_checks, stop] at f
  have done : step ⟨some .done, .inr last.var, mergeChecks e₂ last⟩ =
      some ⟨none, .inr last.var, mergeChecks e₂ last⟩ := rfl
  have inc : preds true = TilingFormulaEncoding.incoming T m :=
    TilingEdgeTM.result_eq_edge T ⟨m, true⟩ words hlen hs hp hone
  have out : preds false = TilingFormulaEncoding.outgoing T m :=
    TilingEdgeTM.result_eq_edge T ⟨m, false⟩ words hlen hs hp hone
  have exactOutput := TilingCheckStreamTM.result_eq_matching_checks T tile m preds inc out
  refine ⟨_, widen (thenRun a (thenRun (one b) (thenRun c (thenRun (one startChecks) (thenRun f (one done)))))) ?_,
    rfl, output.trans exactOutput, suffix⟩
  have clock := checks_clock w d i (preds true).length (preds false).length
    (TilingEdgeTM.result_length ⟨m, true⟩ w words hlen) (TilingEdgeTM.result_length ⟨m, false⟩ w words hlen)
  unfold timeBound
  dsimp only [i] at clock ⊢
  omega

end NPOracle.GridTiling.TilingMatchingBlockTM
