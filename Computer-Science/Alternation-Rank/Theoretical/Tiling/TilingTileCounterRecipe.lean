import Theoretical.Tiling.TilingTileCounterRecipeModel

namespace NPOracle.GridTiling.TilingTileSeedRecipe

private theorem feature_card (w : Nat) : Fintype.card (Feature w) = 8*w+5 := by
  simp only [Feature, Matching, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit,
    Fintype.card_bool, Fintype.card_fin]
  omega

private theorem presence_wire (w d : Nat) (m : Matching) :
    TilingFeatureMarkerTM.slotWire w d (.presence m) = (2+2*(matchingSlots m).val)*w+(2+(matchingSlots m).val) := by
  unfold TilingFeatureMarkerTM.slotWire
  change w+w+1+(1+(0+(1+(w+w))*(matchingSlots m).val)) = _
  ring

private theorem key_wire (w : Nat) (m : Matching) (col : Bool) :
    TilingKeyRowTM.firstKeyWire w m col = (2+2*(matchingSlots m).val+(if col then 1 else 0))*w+(3+(matchingSlots m).val) := by
  cases col <;> simp only [TilingKeyRowTM.firstKeyWire, TilingKeyAddressTM.indexBase, Bool.false_eq_true, ite_false, ite_true] <;> ring

private theorem identity_wire (w : Nat) : TilingIdentityChecksTM.initialWire w = 10*w+6 := by
  rw [TilingIdentityChecksTM.initialWire, feature_card]
  omega

private theorem check_wire (w d : Nat) (m : Matching) : TilingCheckStreamTM.firstWire w d m =
    10*w+6+d+(matchingSlots m).val*(d*d) := by
  rw [TilingCheckStreamTM.firstWire, feature_card]
  omega

private theorem repeat_counter {d : Nat} (w : Nat) (tile : Fin d) (i : Nat) (c : CounterTerm) :
    (List.replicate i c).flatMap (fun term => List.replicate (term.count w tile) ()) =
      List.replicate (i*c.count w tile) () := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, List.replicate_append_replicate]
    congr 1
    rw [Nat.succ_mul, Nat.add_comm]

/-- Expanding the fixed unary recipe gives precisely the counters expected
by the finite template loader. -/
theorem counter_exact {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool)
    (source : CountSource) :
    (counterTerms source).flatMap (fun term => List.replicate (term.count w tile) ()) = (value T tile words).count source := by
  cases source with
  | width => simp [counterTerms, CounterTerm.count, value]
  | half h => cases h <;> simp [counterTerms, CounterTerm.count, value]
  | marker m => cases m with
    | real =>
      change List.replicate w () ++ (List.replicate w () ++ List.replicate 1 ()) = List.replicate (w+w+1) ()
      simp only [List.replicate_append_replicate, Nat.add_assoc]
    | presence m =>
      simp only [counterTerms, List.flatMap_append]
      rw [repeat_counter, repeat_counter]
      simp only [CounterTerm.count, Nat.mul_one, List.replicate_append_replicate, value, presence_wire]
  | row m col =>
    simp only [counterTerms, List.flatMap_append]
    rw [repeat_counter, repeat_counter]
    simp only [CounterTerm.count, Nat.mul_one, List.replicate_append_replicate, value, key_wire]
  | identity =>
    simp only [counterTerms, List.flatMap_append]
    rw [repeat_counter, repeat_counter]
    simp only [CounterTerm.count, Nat.mul_one, List.replicate_append_replicate, value, identity_wire]
  | check m =>
    simp only [counterTerms, List.flatMap_append]
    rw [repeat_counter, repeat_counter, repeat_counter]
    simp only [CounterTerm.count, Nat.mul_one,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.replicate_append_replicate, value, check_wire]

end NPOracle.GridTiling.TilingTileSeedRecipe
