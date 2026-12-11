import Theoretical.Tiling.TilingKeyTestTMModel
import Theoretical.Tiling.TilingKeyInputTM
import Theoretical.Tiling.TilingAgreementTM

namespace NPOracle.GridTiling.TilingKeyTestTM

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

private theorem key_injective : Function.Injective keyPhase.slot := by intro x y h; cases h; rfl

private theorem image_key (k prior : TilingKeyInputTM.Cfg) (a : TilingAgreementTM.Cfg) :
    StackPhaseLink.image keyPhase (tapes prior a) k =
      ⟨some (k.l.elim .afterKey Label.key), .inl k.var, tapes k a⟩ := by
  have h := StackPhaseLink.place_agrees keyPhase key_injective (tapes prior a) (tapes k a)
    k.stk (fun _ => rfl) (fun j missing => by
      cases j with
      | key j => exact False.elim (missing ⟨j, rfl⟩)
      | agreement j => cases j <;> rfl)
  unfold StackPhaseLink.image
  rw [h]
  rfl

private def mergeAgreement (k : TilingKeyInputTM.Cfg) (a : TilingAgreementTM.Cfg) : Tapes
  | .key (.key (.splice .output)) => a.stk .body
  | j => tapes k a j

private theorem agreement_injective : Function.Injective agreementPhase.slot := by
  intro x y h
  cases x <;> cases y <;> cases h <;> rfl

private theorem image_agreement (k : TilingKeyInputTM.Cfg) (a prior : TilingAgreementTM.Cfg) :
    StackPhaseLink.image agreementPhase (tapes k prior) a =
      ⟨some (a.l.elim .done Label.agreement), .inr a.var, mergeAgreement k a⟩ := by
  have h := StackPhaseLink.place_agrees agreementPhase agreement_injective (tapes k prior) (mergeAgreement k a)
    a.stk (fun j => by cases j <;> rfl) (fun j missing => by
      cases j with
      | key j =>
        cases j with
        | key j =>
          cases j with
          | splice j =>
            cases j with
            | output => exact False.elim (missing ⟨.body, rfl⟩)
            | _ => rfl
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

private theorem load_agreement (k : TilingKeyInputTM.Cfg) (i : Nat) :
    tapes k (TilingAgreementTM.start i []) =
      mergeAgreement k (TilingAgreementTM.start i (k.stk (.key (.splice .output)))) := by
  funext j
  cases j with
  | key j =>
    cases j with
    | key j => cases j with | splice j => cases j <;> rfl | _ => rfl
    | _ => rfl
  | agreement j => cases j <;> rfl

private theorem key_length {w : Nat} (m : Matching) (column : Bool) (pos : Fin w)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w) :
    (TilingKeyAddressTM.result m column pos words).length ≤ 500 * (w + 1)^3 := by
  let base := TilingKeyAddressTM.indexBase w column
  have hb : base ≤ w := by unfold base TilingKeyAddressTM.indexBase; split <;> omega
  have pred := TilingPredecessorTM.result_length base pos
  have square : (base + w + 1)^2 ≤ (2*w + 1)^2 := Nat.pow_le_pow_left (by omega) 2
  have pred := pred.trans (Nat.mul_le_mul_left _ square)
  have edge := TilingEdgeTM.result_length ⟨m, true⟩ w words hlen
  have fit := pos.isLt
  unfold TilingKeyAddressTM.result
  change (if TilingKeyAddressTM.affected m column then _ else TilingFormulaEncoding.wire (base + pos.val)).length ≤ _
  split <;> simp [TilingFormulaEncoding.select, TilingFormulaEncoding.both, TilingFormulaEncoding.either,
    TilingFormulaEncoding.all, TilingFormulaEncoding.any, TilingFormulaEncoding.neg, TilingFormulaEncoding.wire,
    FormulaWireBlockTM.atomBits, unary, List.finRange_succ]
  all_goals nlinarith only [edge, pred, hb, fit, Nat.zero_le (w^2), Nat.zero_le (w^3)]

theorem run_key_test {w : Nat} (m : Matching) (col : Bool) (pos : Fin w) (i : Nat)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start m col pos i words) (some last) (timeBound w i)) ∧
      machine.step last = none ∧ last.stk (.agreement (.splice .output)) =
        TilingFormulaEncoding.agree (TilingFormulaEncoding.wire i) (TilingKeyAddressTM.result m col pos words) := by
  let k₀ := TilingKeyInputTM.start m col pos words
  let a₀ := TilingAgreementTM.start i []
  obtain ⟨k, run, halted, body, _⟩ := TilingKeyInputTM.run_from_counters m col pos words hlen
  change TilingKeyInputTM.Cfg at k
  have stop : k.l = none := by
    obtain ⟨l, r, t⟩ := k
    cases l with | none => rfl | some l => cases halted
  have first := StackPhaseLink.embed_run keyPhase key_injective (fun _ => rfl)
    (tapes k₀ a₀) TilingKeyInputTM.instructions instructions (fun _ => rfl) run
  rw [image_key, image_key, stop] at first
  let bits := k.stk (.key (.splice .output))
  let a := TilingAgreementTM.start i bits
  have enter : step ⟨some .afterKey, .inl k.var, tapes k a₀⟩ =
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
  have eq : bits = TilingKeyAddressTM.result m col pos words := body
  rw [eq] at out
  refine ⟨_, widen (thenRun first (thenRun (one enter) (thenRun compile (one done)))) ?_, rfl, out⟩
  have len := key_length m col pos words hlen
  unfold timeBound TilingAgreementTM.timeBound
  rw [eq]
  omega

/-- Compile a complete key-address feature test from unary coordinate and
feature-slot counters and the three side words, with the original encoding. -/
theorem run_encoded_key_test {w d : Nat} (T : Instance w d) (m : Matching) (col : Bool) (pos : Fin w)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w)
    (hs : readNat (words .side) = T.side) (hp : readNat (words .previous) = T.side - 1)
    (hone : 0 < w → readNat (words .one) = 1) :
    ∃ last, Nonempty (EvalsToInTime machine.step (start m col pos (slotWire d m col pos) words)
      (some last) (timeBound w (slotWire d m col pos))) ∧ machine.step last = none ∧
        last.stk (.agreement (.splice .output)) = TilingFormulaEncoding.featureTests T (slot d m col pos) := by
  obtain ⟨last, run, stopped, out⟩ := run_key_test m col pos (slotWire d m col pos) words hlen
  rw [TilingKeyAddressTM.result_eq_key_address T m col pos words hlen hs hp hone] at out
  unfold TilingFormulaEncoding.featureTests slot
  rw [Equiv.symm_apply_apply]
  exact ⟨last, run, stopped, out⟩

end NPOracle.GridTiling.TilingKeyTestTM
