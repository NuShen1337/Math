import Theoretical.Tiling.TilingFeatureMarkerTMModel
import Theoretical.Tiling.TilingLocalTestTM
import Theoretical.Tiling.TilingAgreementTM

namespace NPOracle.GridTiling.TilingFeatureMarkerTM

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

private theorem body_injective : Function.Injective bodyPhase.slot := by intro x y h; cases h; rfl

private theorem image_body (k prior : TilingLocalTestTM.Cfg) (a : TilingAgreementTM.Cfg) :
    StackPhaseLink.image bodyPhase (tapes prior a) k =
      ⟨some (k.l.elim .afterBody Label.body), .inl k.var, tapes k a⟩ := by
  have h := StackPhaseLink.place_agrees bodyPhase body_injective (tapes prior a) (tapes k a)
    k.stk (fun _ => rfl) (fun j missing => by
      cases j with
      | body j => exact False.elim (missing ⟨j, rfl⟩)
      | agreement j => cases j <;> rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def mergeAgreement (k : TilingLocalTestTM.Cfg) (a : TilingAgreementTM.Cfg) : Tapes
  | .body (.splice .output) => a.stk .body
  | j => tapes k a j

private theorem agreement_injective : Function.Injective agreementPhase.slot := by
  intro x y h
  cases x <;> cases y <;> cases h <;> rfl

private theorem image_agreement (k : TilingLocalTestTM.Cfg) (a prior : TilingAgreementTM.Cfg) :
    StackPhaseLink.image agreementPhase (tapes k prior) a =
      ⟨some (a.l.elim .done Label.agreement), .inr a.var, mergeAgreement k a⟩ := by
  have h := StackPhaseLink.place_agrees agreementPhase agreement_injective (tapes k prior) (mergeAgreement k a)
    a.stk (fun j => by cases j <;> rfl) (fun j missing => by
      cases j with
      | body j =>
        cases j with
        | splice j =>
          cases j with
          | output => exact False.elim (missing ⟨.body, rfl⟩)
          | _ => rfl
        | _ => rfl
      | agreement j =>
        cases j with
        | body => rfl
        | atom j => exact False.elim (missing ⟨.atom j, rfl⟩)
        | splice j => exact False.elim (missing ⟨.splice j, rfl⟩))
  unfold StackPhaseLink.image
  rw [h]
  rfl

private theorem load_agreement (k : TilingLocalTestTM.Cfg) (i : Nat) :
    tapes k (TilingAgreementTM.start i []) =
      mergeAgreement k (TilingAgreementTM.start i (k.stk (.splice .output))) := by
  funext j
  cases j with
  | body j => cases j with | splice j => cases j <;> rfl | _ => rfl
  | agreement j => cases j <;> rfl

private theorem marker_length (mark : Marker) (w : Nat) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w) :
    (TilingLocalTestTM.result mark.job w words).length ≤ 500 * (w+1)^3 := by
  cases mark with
  | real =>
    change 3 ≤ _
    nlinarith only [Nat.zero_le (w^2), Nat.zero_le (w^3)]
  | presence m =>
    have a := TilingEdgeTM.result_length ⟨m, true⟩ w words hlen
    have b := TilingEdgeTM.result_length ⟨m, false⟩ w words hlen
    simp [TilingLocalTestTM.result, Marker.job, TilingLocalTestTM.Test.result,
      TilingFormulaEncoding.either, TilingFormulaEncoding.any, List.finRange_succ, unary]
    nlinarith only [a, b, Nat.zero_le (w^2), Nat.zero_le (w^3)]

theorem run_marker_test (mark : Marker) (w i : Nat) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start mark w i words) (some last) (timeBound w i)) ∧
      machine.step last = none ∧ last.stk (.agreement (.splice .output)) =
        TilingFormulaEncoding.agree (TilingFormulaEncoding.wire i) (TilingLocalTestTM.result mark.job w words) := by
  let k₀ := TilingLocalTestTM.start mark.job w words
  let a₀ := TilingAgreementTM.start i []
  obtain ⟨k, run, halted, body⟩ := TilingLocalTestTM.run_test mark.job w words hlen
  change TilingLocalTestTM.Cfg at k
  have stop : k.l = none := by
    obtain ⟨l, r, t⟩ := k
    cases l with | none => rfl | some l => cases halted
  have first := StackPhaseLink.embed_run bodyPhase body_injective (fun _ => rfl)
    (tapes k₀ a₀) TilingLocalTestTM.instructions instructions (fun _ => rfl) run
  rw [image_body, image_body, stop] at first
  let bits := k.stk (.splice .output)
  let a := TilingAgreementTM.start i bits
  have enter : step ⟨some .afterBody, .inl k.var, tapes k a₀⟩ =
      some ⟨some (.agreement (.atom .begin)), .inr (.inl FormulaWireBlockTM.clear), mergeAgreement k a⟩ := by
    rw [show tapes k a₀ = mergeAgreement k a from load_agreement k i]
    rfl
  obtain ⟨last, agree, stopAgree, out, _⟩ := TilingAgreementTM.run_agreement i bits
  change TilingAgreementTM.Cfg at last
  have lastLabel : last.l = none := by
    obtain ⟨l, r, t⟩ := last
    cases l with | none => rfl | some l => cases stopAgree
  have compile := StackPhaseLink.embed_run agreementPhase agreement_injective (fun _ => rfl)
    (tapes k a₀) TilingAgreementTM.instructions instructions (fun _ => rfl) agree
  rw [image_agreement, image_agreement, lastLabel] at compile
  have done : step ⟨some .done, .inr last.var, mergeAgreement k last⟩ =
      some ⟨none, .inr last.var, mergeAgreement k last⟩ := rfl
  have eq : bits = TilingLocalTestTM.result mark.job w words := body
  rw [eq] at out
  refine ⟨_, widen (thenRun first (thenRun (one enter) (thenRun compile (one done)))) ?_, rfl, out⟩
  have len := marker_length mark w words hlen
  unfold timeBound TilingAgreementTM.timeBound
  rw [eq]
  omega

/-- Emit exactly the agreement test for a matching-presence slot or for
the real-mark slot of the original feature record. -/
theorem run_encoded_marker {w d : Nat} (T : Instance w d) (mark : Marker)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start mark w (slotWire w d mark) words)
      (some last) (timeBound w (slotWire w d mark))) ∧ machine.step last = none ∧
        last.stk (.agreement (.splice .output)) = TilingFormulaEncoding.featureTests T (slot w d mark) := by
  obtain ⟨last, run, stopped, out⟩ := run_marker_test mark w (slotWire w d mark) words hlen
  have body : TilingLocalTestTM.result mark.job w words = TilingFormulaEncoding.feature T mark.feature := by
    cases mark with
    | real => rfl
    | presence m => exact TilingLocalTestTM.result_eq_presence T m words hlen hs hp hone
  rw [body] at out
  unfold TilingFormulaEncoding.featureTests slot
  rw [Equiv.symm_apply_apply]
  exact ⟨last, run, stopped, out⟩

end NPOracle.GridTiling.TilingFeatureMarkerTM
