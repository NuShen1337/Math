import Theoretical.Rank.RankThresholdSearchModel
import Theoretical.Rank.EncodingConsumption
import Theoretical.Rank.GlobalRankEncoding
import Theoretical.Witness.OrderedLayer
import Theoretical.Rank.RankRealization

namespace NPOracle

open ThresholdEncoding (unary readUnary_encode unary_length encodeNat encodeNat_length encodeSigns
  encodeSigns_length readSigns_encode readUnary_length readNat)

private theorem encode_zero : encodeNat 0 = [] :=
  List.length_eq_zero_iff.mp (by rw [encodeNat_length]; rfl)

namespace OracleDecision

theorem eval_mapAddress {A B X : Type} (P : OracleDecision A X) (encode : A → B) (answer : B → Bool) :
    (P.mapAddress encode).eval answer = P.eval (answer ∘ encode) := by
  induction P with
  | result => rfl
  | ask a next ih => exact ih (answer (encode a))

theorem trace_mapAddress {A B X : Type} (P : OracleDecision A X) (encode : A → B) (answer : B → Bool) :
    (P.mapAddress encode).trace answer = (P.trace (answer ∘ encode)).map encode := by
  induction P with
  | result => rfl
  | ask a next ih =>
    change encode a :: (mapAddress encode (next (answer (encode a)))).trace answer =
      encode a :: ((next (answer (encode a))).trace (answer ∘ encode)).map encode
    rw [ih]

end OracleDecision

private theorem at_least_iff_of_exact {n : Nat} {G : SignedDAG n} {g : Transcript n → Bool}
    {H : System n} {value cut : Nat} (h : IsRank G g H value) :
    RankAtLeast G g H cut ↔ cut ≤ value := by
  constructor
  · exact h.2 cut
  · intro hcut
    obtain ⟨F, _, spec⟩ := rank_levels h
    have step := spec ⟨cut, Nat.lt_succ_of_le hcut⟩
    exact rank_monotone step.2.1 step.2.2.1

namespace GlobalRankEncoding

private theorem parsed_size {input : List Bool} {I : Instance}
    (h : readInstance input = some I) :
    I.queries + 1 + 2 * (I.queries * I.queries) + (ActualRankEncoding.encodeCircuit I.outputCircuit).length ≤
      input.length := by
  cases hu : ThresholdEncoding.readUnary input with
  | none => simp [readInstance, RankHeaderTM.readHeader, hu] at h
  | some head =>
    obtain ⟨n, rest⟩ := head
    have hlen := readUnary_length hu
    by_cases room : 2 * (n * n) ≤ rest.length
    · cases hc : ActualRankEncoding.readCircuit n (rest.drop (2 * (n * n))) with
      | none =>
        simp [readInstance, RankHeaderTM.readHeader, hu, room, bind, hc] at h
      | some data =>
        obtain ⟨out, suffix⟩ := data
        have hs := congrArg List.length (ActualRankEncoding.readCircuit_prefix hc)
        simp only [List.length_drop, List.length_append] at hs
        simp only [readInstance, RankHeaderTM.readHeader, hu, bind, Option.bind_some, ite_eq_left room,
          hc, Option.pure_def, Option.some.injEq] at h
        subst I
        dsimp only
        omega
    · simp [readInstance, RankHeaderTM.readHeader, hu, room, bind] at h

theorem thresholdWord_correct (I : Instance) (cut : Nat) :
    Language (thresholdWord I cut) ↔
      RankAtLeast I.signs.graph I.outputCircuit.eval (topSystem I.queries) cut := by
  unfold thresholdWord Language
  rw [readInstance_encode]
  simp [Accepts]

theorem thresholdHeader_length {input : List Bool} {I : Instance}
    (h : readInstance input = some I) : (thresholdWord I 0).length ≤ input.length := by
  simpa [thresholdWord, encodeInstance, encode_zero, Nat.add_assoc] using parsed_size h

theorem read_thresholdHeader (I : Instance) (tail : List Bool) :
    readInstance (thresholdWord I 0 ++ tail) = some { I with threshold := readNat tail } := by
  let signs := encodeSigns I.signs
  let circuit := ActualRankEncoding.encodeCircuit I.outputCircuit
  have signed : ThresholdEncoding.readSigns I.queries signs = I.signs := by
    simpa [signs] using readSigns_encode I.signs []
  have split : RankHeaderTM.readHeader (thresholdWord I 0 ++ tail) =
      some ⟨I.queries, signs, circuit ++ tail⟩ := by
    have hw : signs.length = 2 * (I.queries * I.queries) := encodeSigns_length I.signs
    have hbits : thresholdWord I 0 ++ tail = unary I.queries ++ (signs ++ (circuit ++ tail)) := by
      simp [thresholdWord, encodeInstance, encode_zero, List.append_assoc, signs, circuit]
    rw [hbits]
    simp [RankHeaderTM.readHeader, bind, ← hw]
  simp [readInstance, split, circuit, signed, bind]

/-- T5 for structural rank at the bit-string oracle interface. The query
length bound holds even when the supplied threshold uses a noncanonical encoding. -/
theorem exactValueProgram_spec {input : List Bool} {I : Instance}
    (h : readInstance input = some I) :
    let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
    let P := exactValueProgram input
    IsRank I.signs.graph I.outputCircuit.eval (topSystem I.queries) (P.eval answer) ∧
      (P.eval answer).size ≤ I.queries ∧
      (P.trace answer).length = I.queries ∧ I.queries ≤ input.length ∧
      ∀ word ∈ P.trace answer, word.length ≤ input.length + I.queries := by
  dsimp only
  classical
  let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
  let R := OracleDiagonal.rankSearch 0 I.queries
  have hparse : exactValueProgram input = R.mapAddress (thresholdWord I) := by simp [exactValueProgram, h, R]
  let top := topSystem I.queries
  have hvalid : Respects I.signs.graph top := fun _ _ _ _ _ => trivial
  obtain ⟨value, hval⟩ := rank_exists I.signs.graph I.outputCircuit.eval top hvalid
  have hbound := rank_bound hvalid hval.1
  have he : answer ∘ thresholdWord I = fun cut => decide (cut ≤ value) := by
    funext cut
    exact decide_eq_decide.mpr ((thresholdWord_correct I cut).trans (at_least_iff_of_exact hval))
  have hresult : (exactValueProgram input).eval answer = value := by
    rw [hparse, OracleDecision.eval_mapAddress, he]
    exact OracleDiagonal.rankSearch_ordered 0 I.queries value (Nat.zero_le _) (by simpa using hbound)
  have trace := OracleDiagonal.rankSearch_trace 0 I.queries (answer ∘ thresholdWord I)
  have hlength := parsed_size h
  change IsRank _ _ _ ((exactValueProgram input).eval answer) ∧ _ ∧ _ ∧ _ ∧ _
  rw [hresult]
  refine ⟨hval, Nat.size_le.mpr hbound, ?_, by omega, ?_⟩
  · rw [hparse, OracleDecision.trace_mapAddress, List.length_map]
    exact trace.1
  · intro word hw
    rw [hparse, OracleDecision.trace_mapAddress] at hw
    obtain ⟨cut, hcut, rfl⟩ := List.mem_map.mp hw
    have hsize : cut.size ≤ I.queries := Nat.size_le.mpr (by simpa using (trace.2 cut hcut).2)
    simp only [thresholdWord, encodeInstance, List.length_append, unary_length, encodeSigns_length, encodeNat_length]
    omega

/-- A single call to the exact-value function decides the encoded threshold. -/
theorem language_iff_exactValue {input : List Bool} {I : Instance} (h : readInstance input = some I) :
    let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
    Language input ↔ I.threshold ≤ (exactValueProgram input).eval answer := by
  change (∃ J, readInstance input = some J ∧ Accepts J) ↔ _
  rw [h]
  simp only [Option.some.injEq, exists_eq_left']
  exact at_least_iff_of_exact (exactValueProgram_spec h).1

end GlobalRankEncoding

namespace ActualRankEncoding

private theorem parsed_size {input : List Bool} {I : Instance}
    (h : readInstance input = some I) :
    I.queries + 1 + 2 * (I.queries * I.queries) +
      (encodeFields (fun i => encodeCircuit (I.localCircuit i))).length + (encodeCircuit I.outputCircuit).length ≤
      input.length := by
  cases hu : ThresholdEncoding.readUnary input with
  | none => simp [readInstance, hu] at h
  | some head =>
    obtain ⟨n, rest⟩ := head
    have hlen := readUnary_length hu
    by_cases room : 2 * (n * n) ≤ rest.length
    · cases hf : readFields (fun i : Fin n => readCircuit i.val) (rest.drop (2 * (n * n))) with
      | none => simp [readInstance, hu, room, bind, hf] at h
      | some fields =>
        obtain ⟨localCircuits, afterLocals⟩ := fields
        cases hc : readCircuit n afterLocals with
        | none => simp [readInstance, hu, room, bind, hf, hc] at h
        | some data =>
          obtain ⟨out, suffix⟩ := data
          have hl := congrArg List.length (readCircuitFields_prefix hf)
          have hs := congrArg List.length (readCircuit_prefix hc)
          simp only [List.length_drop, List.length_append] at hl hs
          simp only [readInstance, hu, bind, Option.bind_some, ite_eq_left room, hf, hc,
            Option.pure_def, Option.some.injEq] at h
          subst I
          dsimp only
          omega
    · simp [readInstance, hu, room, bind] at h

theorem thresholdWord_correct (I : Instance) (cut : Nat) :
    Language (thresholdWord I cut) ↔ Respects I.signs.graph I.system ∧
      RankAtLeast I.signs.graph I.outputCircuit.eval I.system cut := by
  rw [thresholdWord, encoded_iff]
  rfl

theorem thresholdHeader_length {input : List Bool} {I : Instance}
    (h : readInstance input = some I) : (thresholdWord I 0).length ≤ input.length := by
  simpa [thresholdWord, encodeInstance, encode_zero, Nat.add_assoc] using parsed_size h

theorem read_thresholdHeader (I : Instance) (tail : List Bool) :
    readInstance (thresholdWord I 0 ++ tail) = some { I with threshold := readNat tail } := by
  have fields := readFields_encode (fun _ => encodeCircuit) (fun (i : Fin I.queries) => readCircuit i.val)
    I.localCircuit (fun i rest => readCircuit_encode (I.localCircuit i) rest) (encodeCircuit I.outputCircuit ++ tail)
  have room : 2 * (I.queries * I.queries) ≤ (encodeSigns I.signs ++
      (encodeFields (fun i => encodeCircuit (I.localCircuit i)) ++ (encodeCircuit I.outputCircuit ++ tail))).length := by simp
  simp only [thresholdWord, encodeInstance, encode_zero, List.append_nil, List.append_assoc, readInstance,
    readUnary_encode, bind, Option.bind_some, ite_eq_left room, readSigns_encode,
    List.drop_left' (encodeSigns_length I.signs), fields, readCircuit_encode, Option.pure_def]

/-- Exact actual rank at the bit-string oracle interface, with zero on a
decoded system rejected by the sign check. -/
theorem exactValueProgram_spec {input : List Bool} {I : Instance}
    (h : readInstance input = some I) :
    let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
    let P := exactValueProgram input
    (Respects I.signs.graph I.system → IsRank I.signs.graph I.outputCircuit.eval I.system (P.eval answer)) ∧
      (¬ Respects I.signs.graph I.system → P.eval answer = 0) ∧
      (P.eval answer).size ≤ I.queries ∧
      (P.trace answer).length = I.queries ∧ I.queries ≤ input.length ∧
      ∀ word ∈ P.trace answer, word.length ≤ input.length + I.queries := by
  dsimp only
  classical
  let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
  let R := OracleDiagonal.rankSearch 0 I.queries
  have hparse : exactValueProgram input = R.mapAddress (thresholdWord I) := by simp [exactValueProgram, h, R]
  let result := (exactValueProgram input).eval answer
  have good (hvalid : Respects I.signs.graph I.system) :
      IsRank I.signs.graph I.outputCircuit.eval I.system result := by
    obtain ⟨value, hval⟩ := rank_exists I.signs.graph I.outputCircuit.eval I.system hvalid
    have he : answer ∘ thresholdWord I = fun cut => decide (cut ≤ value) := by
      funext cut
      exact decide_eq_decide.mpr ((thresholdWord_correct I cut).trans
        ((and_iff_right hvalid).trans (at_least_iff_of_exact hval)))
    have hresult : result = value := by
      dsimp only [result]
      rw [hparse, OracleDecision.eval_mapAddress, he]
      exact OracleDiagonal.rankSearch_ordered 0 I.queries value (Nat.zero_le _)
        (by simpa using rank_bound hvalid hval.1)
    exact hresult ▸ hval
  have bad (hvalid : ¬ Respects I.signs.graph I.system) : result = 0 := by
    have he : answer ∘ thresholdWord I = fun _ => false := by
      funext cut
      exact decide_eq_false fun yes => hvalid ((thresholdWord_correct I cut).mp yes).1
    have zeroSearch (q : Nat) : (OracleDiagonal.rankSearch 0 q).eval (fun _ => false) = 0 := by
      induction q with
      | zero => rfl
      | succ q ih => exact ih
    dsimp only [result]
    rw [hparse, OracleDecision.eval_mapAddress, he]
    exact zeroSearch _
  have bound : result.size ≤ I.queries := by
    by_cases hc : Respects I.signs.graph I.system
    · exact Nat.size_le.mpr (rank_bound hc (good hc).1)
    · simp [bad hc]
  have trace := OracleDiagonal.rankSearch_trace 0 I.queries (answer ∘ thresholdWord I)
  have hlength := parsed_size h
  change (_ → IsRank _ _ _ result) ∧ (_ → result = 0) ∧ result.size ≤ _ ∧ _ ∧ _ ∧ _
  refine ⟨good, bad, bound, ?_, by omega, ?_⟩
  · rw [hparse, OracleDecision.trace_mapAddress, List.length_map]
    exact trace.1
  · intro word hw
    rw [hparse, OracleDecision.trace_mapAddress] at hw
    obtain ⟨cut, hcut, rfl⟩ := List.mem_map.mp hw
    have hsize : cut.size ≤ I.queries := Nat.size_le.mpr (by simpa using (trace.2 cut hcut).2)
    simp only [thresholdWord, encodeInstance, List.length_append, unary_length, encodeSigns_length, encodeNat_length]
    omega

/-- For a valid signed instance, one exact value and one comparison
recover the decision at its encoded threshold. -/
theorem language_iff_exactValue {input : List Bool} {I : Instance} (h : readInstance input = some I)
    (valid : Respects I.signs.graph I.system) :
    let answer (word : List Bool) := @decide (Language word) (Classical.propDecidable _)
    Language input ↔ I.threshold ≤ (exactValueProgram input).eval answer := by
  change (∃ J, readInstance input = some J ∧ Accepts J) ↔ _
  rw [h]
  simp only [Option.some.injEq, exists_eq_left', Accepts, valid, true_and]
  exact at_least_iff_of_exact ((exactValueProgram_spec h).1 valid)

end ActualRankEncoding

end NPOracle
