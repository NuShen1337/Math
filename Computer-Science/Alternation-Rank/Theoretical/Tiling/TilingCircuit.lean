import Theoretical.Tiling.TilingCircuitModel
import Theoretical.Machines.Circuits.BinaryFormula
import Theoretical.Tiling.TilingVerifier

namespace NPOracle.GridTiling

open BoolFormula

variable {w d : Nat}

private theorem append_snoc {m n : Nat} (a : Transcript m) (b : Transcript n) (p : Bool) :
    Fin.append a (Fin.snoc b p) = Fin.snoc (Fin.append a b) p := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    change Fin.append a (Fin.snoc b p) ((Fin.last n).natAdd m) =
      Fin.snoc (α := fun _ => Bool) (Fin.append a b) p (Fin.last (m + n))
    rw [Fin.append_right, Fin.snoc_last, Fin.snoc_last]
  | cast i =>
    rw [Fin.snoc_castSucc]
    induction i using Fin.addCases with
    | left i =>
      rw [show (i.castAdd n).castSucc = i.castAdd (n + 1) from Fin.ext rfl,
        Fin.append_left, Fin.append_left]
    | right i =>
      rw [show (i.natAdd m).castSucc = i.castSucc.natAdd m from Fin.ext rfl,
        Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private theorem binaryValue_append {m n : Nat} (a : Transcript m) (b : Transcript n) :
    binaryValue (Fin.append a b) = binaryValue a * 2 ^ n + binaryValue b := by
  induction n with
  | zero => rw [Fin.append_right_nil a b rfl]; simp [binaryValue]
  | succ n ih =>
    rw [← Fin.snoc_init_self b, append_snoc]
    simp only [binaryValue_snoc, ih, Nat.pow_succ]
    ring

theorem clockCell_coordinates (u : Transcript (w + w + 1)) :
    (clockCell u).1.val = binaryValue (fun i : Fin w => u (i.castAdd w).castSucc) ∧
    (clockCell u).2.val = binaryValue (fun i : Fin w => u (i.natAdd w).castSucc) := by
  let row : Transcript w := fun i => u (i.castAdd w).castSucc
  let col : Transcript w := fun i => u (i.natAdd w).castSucc
  have splitClock : Fin.init u = Fin.append row col := Fin.append_castAdd_natAdd.symm
  let c : Cell w := (⟨binaryValue row, binary_bound _⟩, ⟨binaryValue col, binary_bound _⟩)
  have hc : clockCell u = c := by
    calc
      clockCell u = finProdFinEquiv.symm (finProdFinEquiv c) := by
        refine congrArg (finProdFinEquiv (m := 2 ^ w) (n := 2 ^ w)).symm (Fin.ext ?_)
        change binaryValue (Fin.init u) = binaryValue col + 2 ^ w * binaryValue row
        rw [splitClock, binaryValue_append]
        ac_rfl
      _ = c := Equiv.symm_apply_apply _ _
  rw [hc]
  exact ⟨rfl, rfl⟩

private theorem addressBits_split (c : Cell w) :
    addressBits c = Fin.append (binaryTranscript w c.1.val) (binaryTranscript w c.2.val) := by
  apply binaryValue_injective
  rw [addressBits, binaryValue_encode, Nat.mod_eq_of_lt (index_bound c), binaryValue_append]
  simp only [binaryValue_encode, Nat.mod_eq_of_lt c.1.isLt, Nat.mod_eq_of_lt c.2.isLt, index]

private theorem addressBits_clockCell (u : Transcript (w + w + 1)) :
    addressBits (clockCell u) = Fin.init u := by
  obtain ⟨hrow, hcol⟩ := clockCell_coordinates u
  rw [addressBits_split, hrow, hcol, encode_binaryValue, encode_binaryValue]
  exact Fin.append_castAdd_natAdd (f := Fin.init u)

private theorem axisValue (v : RecordBits w d) (vertical : Bool) :
    binaryValue (fun i => (axisInput vertical i).eval v) =
      axisCoordinate vertical (clockCell (ClockedLayout.clock v)) := by
  obtain ⟨hrow, hcol⟩ := clockCell_coordinates (ClockedLayout.clock v)
  cases vertical
  · exact hcol.symm
  · exact hrow.symm

private theorem lowBitFormula_correct {α : Type} {n : Nat} (bits : Fin n → BoolFormula α)
    (x : α → Bool) : (lowBitFormula bits).eval x = (binaryValue (fun i => (bits i).eval x) % 2 == 1) := by
  cases n with
  | zero => rfl
  | succ n =>
    let b : Transcript (n + 1) := fun i => (bits i).eval x
    have h := congrArg binaryValue (Fin.snoc_init_self b)
    rw [binaryValue_snoc] at h
    change b (Fin.last n) = (binaryValue b % 2 == 1)
    rw [← h]
    cases b (Fin.last n) <;> simp [bitValue]

private theorem eval_neg_iff {α : Type} (p : BoolFormula α) (v : α → Bool) :
    (neg p).eval v = true ↔ ¬ p.eval v = true := by
  cases h : p.eval v <;> simp [eval, h]

private theorem eval_conj_iff {α : Type} (p q : BoolFormula α) (v : α → Bool) :
    (conj p q).eval v = true ↔ p.eval v = true ∧ q.eval v = true := Iff.of_eq (Bool.and_eq_true _ _)

private theorem insideFormula_correct (T : Instance w d) (v : RecordBits w d) :
    (insideFormula T).eval v = true ↔ inside T (clockCell (ClockedLayout.clock v)) := by
  simp only [insideFormula, eval_conj_iff, wordLt_correct, inside]
  rw [show binaryValue (fun i => (rowInput i).eval v) = _ from axisValue v true,
    show binaryValue (fun i => (columnInput i).eval v) = _ from axisValue v false]
  rfl

private theorem matchedParity_correct (m : Matching) (v : RecordBits w d) :
    (matchedParityFormula m).eval v = true ↔
      (axisCoordinate m.1 (clockCell (ClockedLayout.clock v)) % 2 == 1) = m.2 := by
  rw [matchedParityFormula, eval_agree, lowBitFormula_correct, axisValue]
  rfl

private theorem incomingFormula_correct (T : Instance w d) (m : Matching) (v : RecordBits w d) :
    let c := clockCell (ClockedLayout.clock v)
    (incomingFormula T m).eval v = true ↔
      inside T c ∧ (axisCoordinate m.1 c % 2 == 1) ≠ m.2 ∧ 0 < axisCoordinate m.1 c := by
  simp only [incomingFormula, eval_conj_iff, eval_neg_iff, insideFormula_correct, matchedParity_correct,
    wordLt_correct, axisValue]
  constructor <;> rintro ⟨hc, hp, hn⟩ <;> exact ⟨hc, hp, by omega⟩

private theorem outgoingFormula_correct (T : Instance w d) (m : Matching) (v : RecordBits w d) :
    let c := clockCell (ClockedLayout.clock v)
    (outgoingFormula T m).eval v = true ↔
      inside T c ∧ (axisCoordinate m.1 c % 2 == 1) = m.2 ∧ axisCoordinate m.1 c + 1 < T.side := by
  simp only [outgoingFormula, eval_conj_iff, insideFormula_correct, matchedParity_correct, wordLt_correct,
    axisValue]
  constructor <;> rintro ⟨hc, hp, hn⟩ <;> exact ⟨hc, hp, by omega⟩

private theorem incidentFormula_cases (T : Instance w d) (m : Matching) (v : RecordBits w d) :
    let c := clockCell (ClockedLayout.clock v)
    let fromEarlier := (incomingFormula T m).eval v
    let toLater := (outgoingFormula T m).eval v
    (fromEarlier = false ∧ toLater = false ∧ incidentAt T m c = none) ∨
    (fromEarlier = false ∧ toLater = true ∧ ∃ e, incidentAt T m c = some (c, e)) ∨
    (fromEarlier = true ∧ toLater = false ∧ ∃ z : Fin (2 ^ w),
      z.val + 1 = axisCoordinate m.1 c ∧ incidentAt T m c = some (putAxis m.1 c z, c)) := by
  dsimp only
  have hin := incomingFormula_correct T m v
  have hout := outgoingFormula_correct T m v
  dsimp only at hin hout
  generalize clockCell (ClockedLayout.clock v) = c at hin hout ⊢
  by_cases hc : inside T c
  · have hi : c.1.val < T.side ∧ c.2.val < T.side := hc
    by_cases hap : (axisCoordinate m.1 c % 2 == 1) = m.2
    · have hnotIn : (incomingFormula T m).eval v = false :=
        Bool.eq_false_iff.mpr fun h => (hin.mp h).2.1 hap
      by_cases hs : axisCoordinate m.1 c + 1 < T.side
      · refine Or.inr (Or.inl ⟨hnotIn, hout.mpr ⟨hc, hap, hs⟩,
          putAxis m.1 c ⟨axisCoordinate m.1 c + 1, hs.trans_le T.fits⟩, ?_⟩)
        simp only [incidentAt, dite_eq_left hi, ite_eq_left hap, dite_eq_left hs]
      · refine Or.inl ⟨hnotIn, Bool.eq_false_iff.mpr fun h => hs (hout.mp h).2.2, ?_⟩
        simp only [incidentAt, dite_eq_left hi, ite_eq_left hap, dite_eq_right hs]
    · have hnotOut : (outgoingFormula T m).eval v = false :=
        Bool.eq_false_iff.mpr fun h => hap (hout.mp h).2.1
      by_cases hs : 0 < axisCoordinate m.1 c
      · have hbound (vertical : Bool) : axisCoordinate vertical c < T.side := by
          cases vertical
          · exact hi.2
          · exact hi.1
        have hj := hbound m.1
        let z : Fin (2 ^ w) := ⟨axisCoordinate m.1 c - 1, Nat.lt_of_lt_of_le (by omega) T.fits⟩
        refine Or.inr (Or.inr ⟨hin.mpr ⟨hc, hap, hs⟩, hnotOut, z, ?_, ?_⟩)
        · change axisCoordinate m.1 c - 1 + 1 = _
          omega
        · simp only [incidentAt, dite_eq_left hi, ite_eq_right hap, dite_eq_left hs, z]
      · refine Or.inl ⟨Bool.eq_false_iff.mpr fun h => hs (hin.mp h).2.2, hnotOut, ?_⟩
        simp only [incidentAt, dite_eq_left hi, ite_eq_right hap, dite_eq_right hs]
  · have hi : ¬ (c.1.val < T.side ∧ c.2.val < T.side) := hc
    exact Or.inl ⟨Bool.eq_false_iff.mpr fun h => hc (hin.mp h).1,
      Bool.eq_false_iff.mpr fun h => hc (hout.mp h).1, by simp only [incidentAt, dite_eq_right hi]⟩

private theorem addressInput_noIncoming (T : Instance w d) (m : Matching) (v : RecordBits w d)
    (h : (incomingFormula T m).eval v = false) :
    (fun i => (keyAddressFormula T m i).eval v) = addressBits (clockCell (ClockedLayout.clock v)) := by
  rw [addressBits_clockCell]
  funext i
  cases hm : m.1 <;> induction i using Fin.addCases <;>
    simp [-Fin.natAdd_eq_addNat, keyAddressFormula, hm, h, rowInput, columnInput, clockInput, clockWire, eval, ClockedLayout.clock,
      ClockedLayout.clockSlot, Fin.init]

private theorem addressInput_predecessor (T : Instance w d) (m : Matching) (v : RecordBits w d)
    (h : (incomingFormula T m).eval v = true) (z : Fin (2 ^ w))
    (hz : z.val + 1 = axisCoordinate m.1 (clockCell (ClockedLayout.clock v))) :
    (fun i => (keyAddressFormula T m i).eval v) = addressBits (putAxis m.1 (clockCell (ClockedLayout.clock v)) z) := by
  let c := clockCell (ClockedLayout.clock v)
  change z.val + 1 = axisCoordinate m.1 c at hz
  have hcoord : 0 < axisCoordinate m.1 c := by omega
  have haxis : binaryValue (fun i => (axisInput m.1 i).eval v) = axisCoordinate m.1 c := axisValue v m.1
  have hprev := wordPred_value (axisInput m.1) v (haxis ▸ hcoord)
  rw [haxis] at hprev
  have hprevBits : (fun i => (wordPred (axisInput m.1) i).eval v) = binaryTranscript w z.val := by
    apply binaryValue_injective
    rw [binaryValue_encode, Nat.mod_eq_of_lt z.isLt]
    omega
  have hrow : (fun i => (rowInput i).eval v) = binaryTranscript w c.1.val := by
    apply binaryValue_injective
    rw [binaryValue_encode, Nat.mod_eq_of_lt c.1.isLt]
    exact axisValue v true
  have hcol : (fun i => (columnInput i).eval v) = binaryTranscript w c.2.val := by
    apply binaryValue_injective
    rw [binaryValue_encode, Nat.mod_eq_of_lt c.2.isLt]
    exact axisValue v false
  rw [addressBits_split]
  funext i
  cases hv : m.1
  · rw [hv] at hprevBits
    change (fun i => (wordPred columnInput i).eval v) = _ at hprevBits
    induction i using Fin.addCases with
    | left i => simpa [keyAddressFormula, hv, putAxis] using congrFun hrow i
    | right i => simpa [-Fin.natAdd_eq_addNat, keyAddressFormula, hv, h, putAxis] using congrFun hprevBits i
  · rw [hv] at hprevBits
    change (fun i => (wordPred rowInput i).eval v) = _ at hprevBits
    induction i using Fin.addCases with
    | left i => simpa [keyAddressFormula, hv, h, putAxis] using congrFun hprevBits i
    | right i => simpa [-Fin.natAdd_eq_addNat, keyAddressFormula, hv, putAxis] using congrFun hcol i

private theorem featureFormula_correct (T : Instance w d) (f : Feature w) (v : RecordBits w d) :
    (featureFormula T f).eval v = featureBitsAt T (clockCell (ClockedLayout.clock v)) f := by
  rcases f with _ | ⟨m, key⟩
  · rfl
  · rcases incidentFormula_cases T m v with ⟨hi, ho, he⟩ | ⟨hi, ho, e, he⟩ | ⟨hi, ho, z, hz, he⟩
    · cases key with
      | inl _ => simp [featureFormula, featureBitsAt, matchingKeyAt, eval, hi, ho, he]
      | inr bit => simpa [featureFormula, featureBitsAt, matchingKeyAt, he] using
          (congrFun (addressInput_noIncoming T m v hi) bit)
    · cases key with
      | inl _ => simp [featureFormula, featureBitsAt, matchingKeyAt, eval, hi, ho, he]
      | inr bit => simpa [featureFormula, featureBitsAt, matchingKeyAt, he] using
          (congrFun (addressInput_noIncoming T m v hi) bit)
    · cases key with
      | inl _ => simp [featureFormula, featureBitsAt, matchingKeyAt, eval, hi, ho, he]
      | inr bit => simpa [featureFormula, featureBitsAt, matchingKeyAt, he] using
          (congrFun (addressInput_predecessor T m v hi z hz) bit)

private theorem checkFormula_correct (T : Instance w d) (tile : Fin d) (f : Check d) (v : RecordBits w d) :
    (checkFormula T tile f).eval v = checkBitsAt T ⟨clockCell (ClockedLayout.clock v), tile⟩ f := by
  rcases f with _ | ⟨m, a, b⟩
  · rfl
  · rcases incidentFormula_cases T m v with ⟨hi, ho, he⟩ | ⟨hi, ho, e, he⟩ | ⟨hi, ho, z, hz, he⟩
    · cases hp : permitted T m.1 a b <;> simp [checkFormula, checkBitsAt, eval, hp, hi, ho, he]
    · cases hp : permitted T m.1 a b <;> simp [checkFormula, checkBitsAt, eval, hp, hi, ho, he]
    · let c := clockCell (ClockedLayout.clock v)
      have hn : clockCell (ClockedLayout.clock v) ≠ putAxis m.1 (clockCell (ClockedLayout.clock v)) z := by
        intro heq
        have haxis : axisCoordinate m.1 (putAxis m.1 c z) = z.val := by cases m.1 <;> rfl
        have hh : axisCoordinate m.1 (clockCell (ClockedLayout.clock v)) = z.val :=
          (congrArg (axisCoordinate m.1) heq).trans haxis
        omega
      cases hp : permitted T m.1 a b <;> simp [checkFormula, checkBitsAt, eval, hp, hi, ho, he, hn]

theorem legalFormula_correct (T : Instance w d) (tile : Fin d) (v : RecordBits w d) :
    (legalFormula T tile).eval v = legalAt T ⟨clockCell (ClockedLayout.clock v), tile⟩ := by
  let c := clockCell (ClockedLayout.clock v)
  obtain ⟨hrow, hcol⟩ := clockCell_coordinates (ClockedLayout.clock v)
  have hrow' : ∀ k : Nat, (wordLt rowInput k).eval v = true ↔ c.1.val < k := by
    intro k
    rw [wordLt_correct, hrow]
    rfl
  have hcol' : ∀ k : Nat, (wordLt columnInput k).eval v = true ↔ c.2.val < k := by
    intro k
    rw [wordLt_correct, hcol]
    rfl
  have border (bits : Fin w → RecordFormula w d) (coord : Nat)
      (he : ∀ k, (wordLt bits k).eval v = true ↔ coord < k) (hi : coord < T.side) :
      (borderFormula bits T.side).eval v = true ↔ coord = 0 ∨ coord + 1 = T.side := by
    simp only [borderFormula, eval, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    change ((wordLt bits 1).eval v = true ∨ ¬ (wordLt bits (T.side - 1)).eval v = true) ↔ _
    rw [he, he]
    omega
  have implication (p q : RecordFormula w d) :
      (implies p q).eval v = true ↔ (p.eval v = true → q.eval v = true) := by
    cases hp : p.eval v <;> cases hq : q.eval v <;> simp [implies, eval, hp, hq]
  apply Bool.eq_iff_iff.mpr
  simp only [legalFormula, insideFormula, eval, Bool.and_eq_true, implication, hrow', hcol', legalAt,
    decide_eq_true_eq, beq_iff_eq]
  by_cases hi : c.1.val < T.side ∧ c.2.val < T.side
  · rw [and_iff_right hi, and_iff_right hi, border rowInput _ hrow' hi.1, border columnInput _ hcol' hi.2]
  · exact ⟨fun h => (hi h.1).elim, fun h => (hi h.1).elim⟩

theorem legalFormula_size (T : Instance w d) (tile : Fin d) :
    (legalFormula T tile).size ≤ 16 + 18 * w := by
  have rowSize (k : Nat) := wordLt_size (rowInput (w := w) (d := d)) k 1 (fun _ => Nat.le_refl _)
  have colSize (k : Nat) := wordLt_size (columnInput (w := w) (d := d)) k 1 (fun _ => Nat.le_refl _)
  have hr := rowSize T.side
  have hc := colSize T.side
  have hr₁ := rowSize 1
  have hc₁ := colSize 1
  have hr₂ := rowSize (T.side - 1)
  have hc₂ := colSize (T.side - 1)
  simp only [legalFormula, insideFormula, borderFormula, implies, size]
  omega

private theorem record_eq_parts (x y : RecordBits w d) : x = y ↔
    ClockedLayout.clock x = ClockedLayout.clock y ∧
    ClockedLayout.features x = ClockedLayout.features y ∧ ClockedLayout.replies x = ClockedLayout.replies y := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨hclock, hfeatures, hreplies⟩
    funext i
    induction i using Fin.addCases with
    | left i => exact congrFun hclock i
    | right i =>
      induction i using Fin.addCases with
      | left i => exact congrFun hfeatures i
      | right i => exact congrFun hreplies i

private theorem recordFormula_correct (T : Instance w d) (tile : Fin d) (v : RecordBits w d) :
    (recordFormula T tile).eval v = true ↔
      v = realRecordAt T (standardLayout w d).feature.symm (standardLayout w d).check.symm
        ⟨clockCell (ClockedLayout.clock v), tile⟩ := by
  let clock : Transcript (w + w + 1) := ClockedLayout.clock v
  have phase : (neg (clockInput (Fin.last (w + w)))).eval v = true ↔ clock = clockBits (clockCell clock) false := by
    rw [eval_neg_iff]
    change clock (Fin.last (w + w)) ≠ true ↔ _
    rw [← Bool.eq_false_iff]
    rw [clockBits, addressBits_clockCell]
    exact ⟨fun h => h ▸ (Fin.snoc_init_self clock).symm,
      fun h => (congrFun h _).trans (Fin.snoc_last false (Fin.init clock))⟩
  have feat (i : Fin (Fintype.card (Feature w))) :
      (featureInput ((standardLayout w d).feature.symm i)).eval v = ClockedLayout.features v i := by
    simp [featureInput, featureWire, eval, ClockedLayout.features, ClockedLayout.featureSlot]
  have chk (i : Fin (Fintype.card (Check d))) :
      (checkInput ((standardLayout w d).check.symm i)).eval v = ClockedLayout.replies v i := by
    simp [checkInput, checkWire, eval, ClockedLayout.replies, ClockedLayout.replySlot]
  rw [record_eq_parts (w := w) (d := d)]
  simp only [recordFormula, eval_conj_iff, phase, eval_all, List.all_map, List.all_eq_true, List.mem_finRange,
    true_implies, Function.comp_apply, eval_agree, feat, chk, featureFormula_correct, checkFormula_correct,
    realRecordAt, ClockedLayout.clock_assemble, ClockedLayout.features_assemble,
    ClockedLayout.replies_assemble, funext_iff]
  rfl

/-- The Boolean formula recognizes exactly the real records accepted by the
finite tiling evaluator on the standard field layout. -/
theorem outputFormula_correct (T : Instance w d) (v : RecordBits w d) :
    (outputFormula T).eval v = compiledOutput T v := by
  apply Bool.eq_iff_iff.mpr
  simp only [outputFormula, eval_any, List.any_map, List.any_eq_true, List.mem_finRange, true_and,
    Function.comp_apply, eval_conj_iff, legalFormula_correct, recordFormula_correct, compiledOutput,
    outputAt, Bool.and_eq_true, List.all_eq_true, true_implies, beq_iff_eq, funext_iff]

private theorem axisInput_size (vertical : Bool) (i : Fin w) : (axisInput (d := d) vertical i).size = 1 := by
  cases vertical <;> rfl

private theorem insideFormula_size (T : Instance w d) : (insideFormula T).size ≤ 3 + 6 * w := by
  have hr := wordLt_size (rowInput (w := w) (d := d)) T.side 1 (fun _ => Nat.le_refl _)
  have hc := wordLt_size (columnInput (w := w) (d := d)) T.side 1 (fun _ => Nat.le_refl _)
  simp only [insideFormula, size]
  omega

private theorem matchedParity_size (m : Matching) : (matchedParityFormula (w := w) (d := d) m).size ≤ 4 := by
  cases w with
  | zero => simp only [matchedParityFormula, agree, lowBitFormula, size]; decide
  | succ n => simp only [matchedParityFormula, agree, lowBitFormula, size, axisInput_size]; decide

private theorem incomingFormula_size (T : Instance w d) (m : Matching) :
    (incomingFormula T m).size ≤ 12 + 9 * w := by
  have ha := wordLt_size (axisInput (w := w) (d := d) m.1) 1 1 (fun i => (axisInput_size m.1 i).le)
  have hb := insideFormula_size T
  have hp := matchedParity_size (w := w) (d := d) m
  simp only [incomingFormula, size]
  omega

private theorem outgoingFormula_size (T : Instance w d) (m : Matching) :
    (outgoingFormula T m).size ≤ 10 + 9 * w := by
  have ha := wordLt_size (axisInput (w := w) (d := d) m.1) (T.side - 1) 1 (fun i => (axisInput_size m.1 i).le)
  have hb := insideFormula_size T
  have hp := matchedParity_size (w := w) (d := d) m
  simp only [outgoingFormula, size]
  omega

private theorem keyAddressFormula_size (T : Instance w d) (m : Matching) (i : Fin (w + w)) :
    (keyAddressFormula T m i).size ≤ 31 + 25 * w := by
  have hin := incomingFormula_size T m
  have hr (j : Fin w) := wordPred_size (rowInput (d := d)) j 1 (fun _ => Nat.le_refl _)
  have hc (j : Fin w) := wordPred_size (columnInput (d := d)) j 1 (fun _ => Nat.le_refl _)
  have hs (word : Fin w → RecordFormula w d) (j : Fin w)
      (hx : (word j).size = 1) (hy : (wordPred word j).size ≤ 1 + 1 + w * (4 + 3 * 1)) :
      (select (incomingFormula T m) (wordPred word j) (word j)).size ≤ 31 + 25 * w := by
    simp only [select, size, hx]
    omega
  cases hv : m.1 with
  | false =>
    induction i using Fin.addCases with
    | left j => simp [keyAddressFormula, hv, rowInput, clockInput, size]; omega
    | right j => simpa [-Fin.natAdd_eq_addNat, keyAddressFormula, hv] using hs columnInput j rfl (hc j)
  | true =>
    induction i using Fin.addCases with
    | left j => simpa [keyAddressFormula, hv] using hs rowInput j rfl (hr j)
    | right j => simp [-Fin.natAdd_eq_addNat, keyAddressFormula, hv, columnInput, clockInput, size]; omega

private theorem featureFormula_size (T : Instance w d) (f : Feature w) :
    (featureFormula T f).size ≤ 31 + 25 * w := by
  rcases f with _ | ⟨m, _ | bit⟩
  · simp [featureFormula, size]; omega
  · have hin := incomingFormula_size T m
    have hout := outgoingFormula_size T m
    simp only [featureFormula, size]
    omega
  · exact keyAddressFormula_size T m bit

private theorem checkFormula_size (T : Instance w d) (tile : Fin d) (f : Check d) :
    (checkFormula T tile f).size ≤ 31 + 25 * w := by
  rcases f with _ | ⟨m, a, b⟩
  · simp [checkFormula, size]; omega
  · have hin := incomingFormula_size T m
    have hout := outgoingFormula_size T m
    cases hp : permitted T m.1 a b <;> simp [checkFormula, size, hp] <;> omega

private theorem fieldAgreement_size {n : Nat} (input expected : Fin n → RecordFormula w d)
    (hi : ∀ i, (input i).size = 1) (he : ∀ i, (expected i).size ≤ 31 + 25 * w) :
    (all ((List.finRange n).map fun i => agree (input i) (expected i))).size ≤ 1 + n * (35 + 25 * w) := by
  refine (size_all_le _ (34 + 25 * w) ?_).trans ?_
  · rintro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    have h := he i
    simp only [agree, size, hi]
    omega
  · simp only [List.length_map, List.length_finRange]
    rw [show 34 + 25 * w + 1 = 35 + 25 * w by omega]

private theorem recordFormula_size (T : Instance w d) (tile : Fin d) :
    (recordFormula T tile).size ≤ 6 + queryCount w d * (35 + 25 * w) := by
  let L := standardLayout w d
  have hf := fieldAgreement_size (fun i => featureInput (L.feature.symm i))
    (fun i => featureFormula T (L.feature.symm i)) (fun _ => rfl) (fun i => featureFormula_size T (L.feature.symm i))
  have hc := fieldAgreement_size (fun i => checkInput (L.check.symm i))
    (fun i => checkFormula T tile (L.check.symm i)) (fun _ => rfl) (fun i => checkFormula_size T tile (L.check.symm i))
  dsimp only [L] at hf hc
  simp only [recordFormula, clockInput, size]
  have hs : Fintype.card (Feature w) + Fintype.card (Check d) ≤ queryCount w d := Nat.le_add_left _ _
  have ht := Nat.mul_le_mul_right (35 + 25 * w) hs
  rw [Nat.add_mul] at ht
  omega

/-- The syntax is polynomial in the coordinate width and explicit tile alphabet. -/
theorem outputFormula_size (T : Instance w d) :
    (outputFormula T).size ≤ 1 + d * (24 + 18 * w + queryCount w d * (35 + 25 * w)) := by
  unfold outputFormula
  refine (size_any_le _ (23 + 18 * w + queryCount w d * (35 + 25 * w)) ?_).trans ?_
  · rintro p hp
    obtain ⟨tile, _, rfl⟩ := List.mem_map.mp hp
    have hlegal := legalFormula_size T tile
    have hrecord := recordFormula_size T tile
    simp only [size]
    omega
  · simp only [List.length_map, List.length_finRange]
    rw [show 23 + 18 * w + queryCount w d * (35 + 25 * w) + 1 =
      24 + 18 * w + queryCount w d * (35 + 25 * w) by omega]

theorem lastBitLegalFormula_correct (T : Instance w d) (v : Transcript (queryCount w d + 1)) :
    (lastBitLegalFormula T).eval v = FinalOutput.certifiedBit (compiledOutput T) v := by
  simp only [lastBitLegalFormula, implies, eval, eval_rename, FinalOutput.certifiedBit, FinalOutput.out]
  rw [outputFormula_correct]
  rfl

/-- The two completely compiled rank certificate formulas are satisfiable at
the tiling threshold exactly when the entire grid can be tiled. -/
theorem circuit_rank_thresholds (T : Instance w d) :
    let k := 2 * (T.side * T.side)
    ((∃ v, (structuralRankFormula T (k := k)).eval v = true) ↔ FullTiling T) ∧
    ((∃ v, (lastBitRankFormula T (k := k)).eval v = true) ↔ FullTiling T) := by
  let G := compileSigns (standardLayout w d)
  let out := compiledOutput T
  have ho : (fun v => (outputFormula T).eval v) = out := funext (outputFormula_correct T)
  have hs : Respects G.graph (topSystem (queryCount w d)) := fun _ _ _ _ _ => trivial
  have htop (v : RecordBits w d) : (BoolFormula.literal true).eval v = true ↔
      Certified (topSystem (queryCount w d)) v := ⟨fun _ _ _ _ => trivial, fun _ => rfl⟩
  have hl : Respects (FinalOutput.extendSigns G).graph (FinalOutput.actual out) := by
    rw [FinalOutput.extendSigns_graph]
    exact FinalOutput.actual_respects
  constructor
  · unfold structuralRankFormula
    rw [RankCircuit.verifier_satisfiable G _ hs _ _ htop, ho]
    exact (compiled_thresholds T).1
  · unfold lastBitRankFormula
    rw [RankCircuit.verifier_satisfiable _ _ hl _ _ (fun v =>
      (Bool.eq_iff_iff.mp (lastBitLegalFormula_correct T v)).trans (FinalOutput.certifiedBit_correct out v)),
      FinalOutput.extendSigns_graph]
    exact (compiled_thresholds T).2

theorem tilingThreshold_fits (T : Instance w d) : 2 * (T.side * T.side) < 2 ^ (w + w + 2) := by
  have hprod := Nat.mul_le_mul T.fits T.fits
  rw [Nat.pow_add, Nat.pow_add, show 2 ^ (2 : Nat) = (4 : Nat) from rfl]
  have hpos : 0 < 2 ^ w * 2 ^ w := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  omega

end NPOracle.GridTiling
