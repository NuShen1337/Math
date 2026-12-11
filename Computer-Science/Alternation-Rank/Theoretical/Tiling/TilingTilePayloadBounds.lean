import Theoretical.Tiling.TilingTilePayloadTMModel
import Theoretical.Tiling.TilingFormulaEncoding
import Theoretical.Tiling.TilingFeatureOrder
import Theoretical.Tiling.TilingInput

namespace NPOracle.GridTiling.TilingTilePayloadTM

open ThresholdEncoding TilingFormulaEncoding

private theorem conjunction_length (p q : List Bool) :
    (both p q).length = 6 + p.length + q.length := by
  simp [both, all, show List.finRange 2 = [0, 1] by rfl, unary_length]
  omega

private theorem member_length_le_flatMap {α β : Type} (f : α → List β) (ls : List α) (x : α)
    (h : x ∈ ls) : (f x).length ≤ (ls.flatMap f).length := by
  induction ls with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.length_append]
    · simpa [List.length_append] using (ih h).trans (Nat.le_add_left _ _)

private theorem record_length {w d : Nat} (T : Instance w d) (tile : Fin d) :
    (record T tile).length ≥ (row T tile).features.length + (row T tile).checks.length := by
  simp only [record, conjunction_length, all, row, TilingAllFeaturesTM.featurePayload,
    TilingAllChecksTM.checkPayload, List.length_append]
  omega

/-- The delimiters in the tile payload fit in the size of the serialized
formula that consumes them. -/
theorem row_length_le_formula {w d : Nat} (T : Instance w d) (tile : Fin d) :
    (row T tile).marked.length ≤ (formula T).length := by
  have records := record_length T tile
  have len : (row T tile).marked.length =
      (TilingFormulaEncoding.legal T tile).length + (row T tile).features.length + (row T tile).checks.length + 3 := by
    simp only [TilingRecordFrameTM.Row.marked, TilingRecordFrameTM.markBlock,
      List.length_append, List.length_map, List.length_cons, List.length_nil]
    change (TilingFormulaEncoding.legal T tile).length + 1 + ((row T tile).features.length + 1) +
      ((row T tile).checks.length + 1) = _
    omega
  have h := member_length_le_flatMap (fun i => both (TilingFormulaEncoding.legal T i) (record T i))
    (List.finRange d) tile (by simp)
  rw [conjunction_length] at h
  rw [len]
  simp only [formula, any, List.length_append]
  omega

theorem row_length_le_encoding {w d : Nat} (T : Instance w d) (tile : Fin d) :
    (row T tile).marked.length ≤ (encodeGlobalTiling T).length := by
  refine (row_length_le_formula T tile).trans ?_
  rw [encode_reduction_fields]
  simp only [circuit, List.length_append]
  omega

private theorem matching_length_le_row {w d : Nat} (T : Instance w d) (tile : Fin d) (m : Matching) :
    (TilingFeatureBlockTM.matchingPayload T m).length ≤ (row T tile).marked.length := by
  have h := member_length_le_flatMap (TilingFeatureBlockTM.matchingPayload T) TilingSignWord.matchingOrder m
    (by obtain ⟨a,b⟩ := m; cases a <;> cases b <;> decide)
  have format : TilingAllFeaturesTM.featurePayload T =
      featureTests T (TilingFeatureMarkerTM.slot w d .real) ++
        TilingSignWord.matchingOrder.flatMap (TilingFeatureBlockTM.matchingPayload T) := featureTests_order T
  refine h.trans ?_
  simp only [TilingRecordFrameTM.Row.marked, TilingRecordFrameTM.markBlock, row, format, List.length_append,
    List.length_map]
  omega

private theorem feature_card (w : Nat) : Fintype.card (Feature w) = 8*w+5 := by
  simp only [Feature, Matching, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit,
    Fintype.card_bool, Fintype.card_fin]
  omega

private theorem marker_wire_le (w d : Nat) (mark : TilingFeatureMarkerTM.Marker) :
    TilingFeatureMarkerTM.slotWire w d mark ≤ 12*w+7 := by
  have h := (TilingFeatureMarkerTM.slot w d mark).isLt.trans_eq (feature_card w)
  unfold TilingFeatureMarkerTM.slotWire
  omega

private theorem key_wire_le (w : Nat) (m : Matching) (col : Bool) : TilingKeyRowTM.firstKeyWire w m col ≤ 12*w+7 := by
  have h := Nat.mul_le_mul_right (1+(w+w)) (show (matchingSlots m).val ≤ 3 from by have := (matchingSlots m).isLt; omega)
  unfold TilingKeyRowTM.firstKeyWire
  cases col <;> simp [TilingKeyAddressTM.indexBase] <;> omega

private theorem identity_wire_le (w : Nat) : TilingIdentityChecksTM.initialWire w ≤ 12*w+7 := by
  rw [TilingIdentityChecksTM.initialWire, feature_card]
  omega

private theorem check_wire_le (w d : Nat) (m : Matching) :
    TilingCheckStreamTM.firstWire w d m ≤ 10*w+6+d+4*(d*d) := by
  have h := Nat.mul_le_mul_right (d*d) (Nat.le_of_lt (matchingSlots m).isLt)
  rw [TilingCheckStreamTM.firstWire, feature_card]
  omega

private theorem marker_cap {w n i : Nat} (hw : w ≤ n) (hi : i ≤ 12*n+7) :
    TilingFeatureMarkerTM.timeBound w i ≤ TilingFeatureMarkerTM.timeBound n (12*n+7) := by
  unfold TilingFeatureMarkerTM.timeBound TilingLocalTestTM.timeBound TilingAgreementTM.timeBound
  gcongr

private theorem key_row_cap {w n i : Nat} (hw : w ≤ n) (hi : i ≤ 12*n+7) :
    TilingKeyRowTM.timeBound w i ≤ TilingKeyRowTM.timeBound n (12*n+7) := by
  unfold TilingKeyRowTM.timeBound TilingKeyRowTM.iterationBound TilingKeyRowTM.bankBound TilingKeyTestTM.timeBound
    TilingKeyInputTM.timeBound TilingKeyAddressTM.timeBound TilingAgreementTM.timeBound
  gcongr

private theorem match_time_cap {w d n : Nat} (hw : w ≤ n) (hd : d ≤ n) (m : Matching) :
    TilingMatchingBlockTM.timeBound w d m ≤
      2*TilingEdgeTM.timeBound n +
        TilingMatchingChecksTM.timeBound n (10*n+6+n+4*(n*n))
          (TilingMatchingBlockTM.edgeLength n) (TilingMatchingBlockTM.edgeLength n) + 3 := by
  have hi := (check_wire_le w d m).trans (by gcongr : 10*w+6+d+4*(d*d) ≤ 10*n+6+n+4*(n*n))
  unfold TilingMatchingBlockTM.timeBound TilingEdgeTM.timeBound TilingMatchingChecksTM.timeBound
    TilingMatchingBlockTM.edgeLength TilingPairScheduleTM.timeBound
  gcongr

private def cap (n len : Nat) : Nat :=
  TilingLegalTM.timeBound n + 5*TilingFeatureMarkerTM.timeBound n (12*n+7) +
    8*TilingKeyRowTM.timeBound n (12*n+7) + TilingIdentityChecksTM.timeBound n (12*n+7) +
    4*(2*TilingEdgeTM.timeBound n + TilingMatchingChecksTM.timeBound n (10*n+6+n+4*(n*n))
      (TilingMatchingBlockTM.edgeLength n) (TilingMatchingBlockTM.edgeLength n) + 3) + 18*len + 32

private theorem block_arithmetic {a b c d e x y : Nat} (ha : a ≤ d) (hb : b ≤ e) (hc : c ≤ e) (hx : x ≤ y) :
    a+b+c+2*x+4+(x+1) ≤ d+2*e+3*y+5 := by omega

private theorem total_arithmetic {e a a₀ a₁ a₂ a₃ b b₀ b₁ b₂ b₃ f g h E A K B C n : Nat}
    (he : e ≤ E) (ha : a ≤ A+(n+1)) (hb : b ≤ B)
    (ha₀ : a₀ ≤ A+2*K+3*n+5) (ha₁ : a₁ ≤ A+2*K+3*n+5)
    (ha₂ : a₂ ≤ A+2*K+3*n+5) (ha₃ : a₃ ≤ A+2*K+3*n+5)
    (hb₀ : b₀ ≤ C) (hb₁ : b₁ ≤ C) (hb₂ : b₂ ≤ C) (hb₃ : b₃ ≤ C)
    (hf : f ≤ n) (hg : g ≤ n) (hh : h ≤ n) :
    e+(a+(a₀+a₁)+(a₂+a₃)+(f+1))+(b+(b₀+(b₁+(b₂+b₃)))+2*g+6)+2*h+1 ≤
      E+5*A+8*K+B+4*C+18*n+32 := by omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem clock_cap {w d n len : Nat} (T : Instance w d) (tile : Fin d)
    (hw : w ≤ n) (hd : d ≤ n) (hLen : (row T tile).marked.length ≤ len) : timeBound T tile ≤ cap n len := by
  have hMark (p : TilingFeatureMarkerTM.Marker) :
      TilingFeatureMarkerTM.timeBound w (TilingFeatureMarkerTM.slotWire w d p) ≤
        TilingFeatureMarkerTM.timeBound n (12*n+7) :=
    marker_cap hw ((marker_wire_le w d p).trans (by gcongr))
  have hKey (m : Matching) (col : Bool) :
      TilingKeyRowTM.timeBound w (TilingKeyRowTM.firstKeyWire w m col) ≤ TilingKeyRowTM.timeBound n (12*n+7) :=
    key_row_cap hw ((key_wire_le w m col).trans (by gcongr))
  have hm (m : Matching) : TilingAllFeaturesTM.matchCost T m ≤
      TilingFeatureMarkerTM.timeBound n (12*n+7) + 2*TilingKeyRowTM.timeBound n (12*n+7) + 3*len+5 := by
    exact block_arithmetic (hMark (.presence m)) (hKey m false) (hKey m true)
      ((matching_length_le_row T tile m).trans hLen)
  have hf : (TilingAllFeaturesTM.featurePayload T).length ≤ len := by
    refine le_trans ?_ hLen
    simp [TilingRecordFrameTM.Row.marked, TilingRecordFrameTM.markBlock, row]
    omega
  have hc : (TilingAllChecksTM.checkPayload T tile).length ≤ len := by
    refine le_trans ?_ hLen
    simp [TilingRecordFrameTM.Row.marked, TilingRecordFrameTM.markBlock, row]
    omega
  have hLegal : TilingLegalTM.timeBound w ≤ TilingLegalTM.timeBound n := by
    unfold TilingLegalTM.timeBound
    gcongr
  have hIdentity : TilingIdentityChecksTM.timeBound d (TilingIdentityChecksTM.initialWire w) ≤
      TilingIdentityChecksTM.timeBound n (12*n+7) := by
    have := (identity_wire_le w).trans (by gcongr : 12*w+7 ≤ 12*n+7)
    unfold TilingIdentityChecksTM.timeBound
    gcongr
  have hR : (TilingAllFeaturesTM.realBits T).length ≤ (TilingAllFeaturesTM.featurePayload T).length := by
    have fmt : TilingAllFeaturesTM.featurePayload T = TilingAllFeaturesTM.realBits T ++
        TilingSignWord.matchingOrder.flatMap (TilingFeatureBlockTM.matchingPayload T) := featureTests_order T
    rw [fmt, List.length_append]
    exact Nat.le_add_right _ _
  have hReal : TilingAllFeaturesTM.realCost T ≤ TilingFeatureMarkerTM.timeBound n (12*n+7) + (len+1) :=
    Nat.add_le_add (hMark .real) (Nat.succ_le_succ (hR.trans hf))
  have hm₀ := hm (false,false)
  have hm₁ := hm (false,true)
  have hm₂ := hm (true,false)
  have hm₃ := hm (true,true)
  have hc₀ := match_time_cap hw hd (false,false)
  have hc₁ := match_time_cap hw hd (false,true)
  have hc₂ := match_time_cap hw hd (true,false)
  have hc₃ := match_time_cap hw hd (true,true)
  simp only [timeBound, TilingAllFeaturesTM.timeBound, TilingAllFeaturesTM.scanClock,
    TilingAllChecksTM.timeBound, cap, TilingSignWord.matchingOrder,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact total_arithmetic hLegal hReal hIdentity hm₀ hm₁ hm₂ hm₃ hc₀ hc₁ hc₂ hc₃ hf hc hLen

private def arithmeticCap (n len bankCount push : Nat) : Nat :=
  let j := 12*n+7+n
  let key := TilingKeyTestTM.timeBound n j
  let bank := n+j+2+key*push
  let oneIteration := (2*(5*n+j+6)+7) + key + (bank+1) + (bankCount*(bank+1)+1) + 1
  let rowCost := n*oneIteration + (n*bank+2)
  TilingLegalTM.timeBound n + 5*TilingFeatureMarkerTM.timeBound n (12*n+7) +
    8*rowCost + TilingIdentityChecksTM.timeBound n (12*n+7) +
    4*(2*TilingEdgeTM.timeBound n + TilingMatchingChecksTM.timeBound n (10*n+6+n+4*(n*n))
      (TilingMatchingBlockTM.edgeLength n) (TilingMatchingBlockTM.edgeLength n) + 3) + 18*len + 32

private theorem arithmeticCap_bound (n bankCount push : Nat) :
    arithmeticCap n (2500*(n+1)^7) bankCount push ≤ (10^11*(bankCount+1)*(push+1)) * (n+1)^7 := by
  simp only [arithmeticCap, TilingLegalTM.timeBound, TilingFeatureMarkerTM.timeBound, TilingLocalTestTM.timeBound,
    TilingAgreementTM.timeBound, TilingKeyTestTM.timeBound, TilingKeyInputTM.timeBound, TilingKeyAddressTM.timeBound,
    TilingIdentityChecksTM.timeBound, TilingEdgeTM.timeBound, TilingMatchingChecksTM.timeBound,
    TilingMatchingBlockTM.edgeLength, TilingPairScheduleTM.timeBound]
  ring_nf
  omega

/-- The clock of the finite tile payload compiler is polynomial in any
common bound on the two source dimensions, once the serialized formula is
bounded by the standard source encoding estimate. -/
theorem timeBound_polynomial {w d n : Nat} (T : Instance w d) (tile : Fin d)
    (hw : w ≤ n) (hd : d ≤ n) (hlen : (encodeGlobalTiling T).length ≤ 2500*(n+1)^7) :
    timeBound T tile ≤ (10^11 * (TilingKeyRowTM.bankSlots.length+1) *
      (StackRunSize.machineBound TilingKeyTestTM.machine+1)) * (n+1)^7 :=
  (clock_cap T tile hw hd ((row_length_le_encoding T tile).trans hlen)).trans
    (arithmeticCap_bound n TilingKeyRowTM.bankSlots.length (StackRunSize.machineBound TilingKeyTestTM.machine))

end NPOracle.GridTiling.TilingTilePayloadTM
