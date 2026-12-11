import Theoretical.Tiling.TilingTilePayloadTMModel
import Theoretical.Machines.Core.ThresholdEncoding
import Theoretical.Tiling.TilingDAG

namespace NPOracle.GridTiling.TilingTilePayloadTM

open ThresholdEncoding

private def C (w d : Nat) : Nat := queryCount w d

private theorem coordinates_le (w d : Nat) : w ≤ C w d ∧ d ≤ C w d ∧ d*d ≤ C w d ∧ 1 ≤ C w d := by
  simp only [C, query_count, Nat.pow_two]
  omega

private theorem marker_le (w d : Nat) (mark : TilingFeatureMarkerTM.Marker) :
    TilingFeatureMarkerTM.slotWire w d mark ≤ C w d := by
  have hi := (TilingFeatureMarkerTM.slot w d mark).isLt
  unfold TilingFeatureMarkerTM.slotWire C queryCount
  omega

private theorem firstKey_le (w d : Nat) (m : Matching) (col : Bool) :
    TilingKeyRowTM.firstKeyWire w m col ≤ C w d := by
  have hv := (matchingSlots m).isLt
  have z := Nat.mul_le_mul_right (1+(w+w)) (show (matchingSlots m).val ≤ 3 by omega)
  unfold TilingKeyRowTM.firstKeyWire C
  rw [query_count]
  cases col <;> simp only [TilingKeyAddressTM.indexBase, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem identity_le (w d : Nat) : TilingIdentityChecksTM.initialWire w ≤ C w d := by
  unfold TilingIdentityChecksTM.initialWire C queryCount
  omega

private theorem firstCheck_le (w d : Nat) (m : Matching) : TilingCheckStreamTM.firstWire w d m ≤ C w d := by
  have z := Nat.mul_le_mul_right (d*d) (Nat.le_of_lt (matchingSlots m).isLt)
  simp only [C, queryCount, TilingCheckStreamTM.firstWire, Check, Matching, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  omega

private theorem legal_seed (w d : Nat) (words : TilingLegalTM.Bound → List Bool) (corner : Bool)
    (hlen : ∀ k, (words k).length = w) (k : TilingLegalTM.Stack) :
    ((TilingLegalTM.start w words corner).stk k).length ≤ C w d := by
  have hw := (coordinates_le w d).1
  have h₁ := (coordinates_le w d).2.2.2
  cases k with
  | inl k =>
    cases k <;> simp [TilingLegalTM.start, TilingLegalTM.ready, TilingLegalTM.config, StackBlockLink.stores,
      TilingLegalTM.controls, TilingLegalTM.baseTapes, hlen, hw, h₁]
  | inr k =>
    cases k with
    | bits k => cases k <;> simp [TilingLegalTM.start, TilingLegalTM.ready, TilingLegalTM.config, StackBlockLink.stores, TilingLegalTM.callee]
    | count k => cases k <;> simp [TilingLegalTM.start, TilingLegalTM.ready, TilingLegalTM.config, StackBlockLink.stores, TilingLegalTM.callee]
    | _ => simp [TilingLegalTM.start, TilingLegalTM.ready, TilingLegalTM.config, StackBlockLink.stores, TilingLegalTM.callee]

private theorem edge_seed (w d : Nat) (words : TilingLegalTM.Bound → List Bool) (edge : TilingEdgeTM.Edge)
    (hlen : ∀ k, (words k).length = w) (k : TilingEdgeTM.Stack) :
    ((TilingEdgeTM.start edge w words).stk k).length ≤ C w d := by
  cases k with
  | legal k => exact legal_seed w d words false hlen k
  | parity k => cases k <;> simp [TilingEdgeTM.start, TilingEdgeTM.ready, TilingEdgeTM.config, TilingEdgeTM.tapes]

private theorem agreement_seed (w d i : Nat) (wire : i ≤ C w d) (k : TilingAgreementTM.Stack) :
    ((TilingAgreementTM.start i []).stk k).length ≤ C w d := by
  have h₁ := (coordinates_le w d).2.2.2
  cases k with
  | atom k => cases k <;> simp [TilingAgreementTM.start, TilingAgreementTM.tapes, FormulaWireBlockTM.start,
      FormulaWireBlockTM.ready, FormulaWireBlockTM.config, h₁, wire]
  | splice k =>
    cases k with
    | argument f => cases f <;> simp [TilingAgreementTM.start, TilingAgreementTM.tapes, TilingAgreementTM.spliceTapes,
        FormulaSpliceTM.ready, FormulaSpliceTM.config]
    | _ => simp [TilingAgreementTM.start, TilingAgreementTM.tapes, TilingAgreementTM.spliceTapes,
        FormulaSpliceTM.ready, FormulaSpliceTM.config]
  | body => simp [TilingAgreementTM.start, TilingAgreementTM.tapes]

private theorem marker_seed (w d : Nat) (words : TilingLegalTM.Bound → List Bool) (mark : TilingFeatureMarkerTM.Marker)
    (hlen : ∀ k, (words k).length = w) (k : TilingFeatureMarkerTM.Stack) :
    ((TilingFeatureMarkerTM.start mark w (TilingFeatureMarkerTM.slotWire w d mark) words).stk k).length ≤ C w d := by
  cases k with
  | body k =>
    cases k with
    | edge incoming k => exact edge_seed w d words ⟨mark.job.matching,incoming⟩ hlen k
    | splice k =>
      cases k with
      | argument f => cases f <;> simp [TilingFeatureMarkerTM.start, TilingFeatureMarkerTM.tapes, TilingLocalTestTM.start,
          TilingLocalTestTM.tapes, TilingLocalTestTM.spliceTapes, FormulaSpliceTM.ready, FormulaSpliceTM.config]
      | _ => simp [TilingFeatureMarkerTM.start, TilingFeatureMarkerTM.tapes, TilingLocalTestTM.start,
          TilingLocalTestTM.tapes, TilingLocalTestTM.spliceTapes, FormulaSpliceTM.ready, FormulaSpliceTM.config]
  | agreement k =>
    cases k with
    | body => simp [TilingFeatureMarkerTM.start, TilingFeatureMarkerTM.tapes]
    | atom k => exact agreement_seed w d _ (marker_le w d mark) (.atom k)
    | splice k => exact agreement_seed w d _ (marker_le w d mark) (.splice k)

private theorem keyRow_seed (w d : Nat) (words : TilingLegalTM.Bound → List Bool) (m : Matching) (col : Bool)
    (hlen : ∀ k, (words k).length = w) (k : TilingKeyRowTM.Stack) :
    ((TilingKeyRowTM.start w (TilingKeyRowTM.firstKeyWire w m col) words).stk k).length ≤ C w d := by
  have hw := (coordinates_le w d).1
  have hi := firstKey_le w d m col
  cases k <;> simp [TilingKeyRowTM.start, TilingKeyRowTM.tapes, hlen, hw, hi]

private theorem feature_seed (w d : Nat) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w) (k : TilingAllFeaturesTM.Stack) :
    ((TilingAllFeaturesTM.start w d words).stk k).length ≤ C w d := by
  cases k with
  | realMark k => exact marker_seed w d words .real hlen k
  | matching m k =>
    cases k with
    | presence k => exact marker_seed w d words (.presence m) hlen k
    | row col k => exact keyRow_seed w d words m col hlen k
    | _ => simp [TilingAllFeaturesTM.start, TilingAllFeaturesTM.tapes, TilingFeatureBlockTM.start, TilingFeatureBlockTM.tapes]
  | _ => simp [TilingAllFeaturesTM.start, TilingAllFeaturesTM.tapes]

private theorem flags_seed {w d : Nat} (tile : Fin d) (k : TilingEqualityFlagsTM.Stack) :
    ((TilingEqualityFlagsTM.start tile.val (d-tile.val-1)).stk k).length ≤ C w d := by
  have hd := (coordinates_le w d).2.1
  have hb : tile.val ≤ C w d := tile.isLt.le.trans hd
  have ha : d-tile.val-1 ≤ C w d := by omega
  cases k with
  | count h => cases h <;> simp [TilingEqualityFlagsTM.start, TilingEqualityFlagsTM.ready, TilingEqualityFlagsTM.config,
      TilingEqualityFlagsTM.counts, ha, hb]
  | _ => simp [TilingEqualityFlagsTM.start, TilingEqualityFlagsTM.ready, TilingEqualityFlagsTM.config]

private theorem stream_seed (w d i : Nat) (hi : i ≤ C w d) (k : TilingCheckStreamTM.Stack) :
    ((TilingCheckStreamTM.start (fun _ => []) i []).stk k).length ≤ C w d := by
  cases k <;> simp [TilingCheckStreamTM.start, TilingCheckStreamTM.ready, TilingCheckStreamTM.config, hi]

private theorem identity_seed {w d : Nat} (tile : Fin d) (k : TilingIdentityChecksTM.Stack) :
    ((TilingIdentityChecksTM.start tile.val (d-tile.val-1) (TilingIdentityChecksTM.initialWire w)).stk k).length ≤ C w d := by
  cases k with
  | flags k => exact flags_seed tile k
  | stream k => exact stream_seed w d _ (identity_le w d) k
  | saved => simp [TilingIdentityChecksTM.start, TilingIdentityChecksTM.tapes]

private theorem matching_seed {w d : Nat} (T : Instance w d) (tile : Fin d) (m : Matching)
    (words : TilingLegalTM.Bound → List Bool) (hlen : ∀ k, (words k).length = w) (k : TilingMatchingBlockTM.Stack) :
    ((TilingMatchingBlockTM.start T m tile [] words).stk k).length ≤ C w d := by
  have hd := (coordinates_le w d).2.2.1
  cases k with
  | edge inc k => exact edge_seed w d words ⟨m,inc⟩ hlen k
  | checks k =>
    cases k with
    | schedule k =>
      cases k with
      | flags k => exact flags_seed tile k
      | pair k =>
        cases k <;> simp [TilingMatchingBlockTM.start, TilingMatchingBlockTM.tapes, TilingMatchingBlockTM.checksTapes,
          TilingMatchingChecksTM.start, TilingMatchingChecksTM.tapes, TilingPairScheduleTM.start, TilingPairScheduleTM.frame, hd]
    | stream k =>
      have hi := firstCheck_le w d m
      cases k <;> simp [TilingMatchingBlockTM.start, TilingMatchingBlockTM.tapes, TilingMatchingBlockTM.checksTapes,
        TilingMatchingChecksTM.start, TilingMatchingChecksTM.tapes, TilingCheckStreamTM.start,
        TilingCheckStreamTM.ready, TilingCheckStreamTM.config, hi]

private theorem check_seed {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w) (k : TilingAllChecksTM.Stack) :
    ((TilingAllChecksTM.start T tile words).stk k).length ≤ C w d := by
  cases k with
  | identity k => exact identity_seed tile k
  | matching m k => exact matching_seed T tile m words hlen k
  | _ => simp [TilingAllChecksTM.start, TilingAllChecksTM.tapes]

/-- Every seeded tape is bounded by the number of query fields. In
particular, coordinate and wire indices are unary only in that polynomial
quantity, and the rule tapes contain at most one explicit square table. -/
theorem start_tape_length {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w) (k : Stack) : ((start T tile words).stk k).length ≤ queryCount w d := by
  cases k with
  | legal k => exact legal_seed w d words (tile == T.cornerTile) hlen k
  | features k => exact feature_seed w d words hlen k
  | checks k => exact check_seed T tile words hlen k
  | _ => simp [start, tapes]

end NPOracle.GridTiling.TilingTilePayloadTM
