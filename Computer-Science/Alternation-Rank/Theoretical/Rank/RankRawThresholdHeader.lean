import Theoretical.Rank.RankThresholdSearch
import Theoretical.Rank.RankInstanceTM

namespace NPOracle

open ThresholdEncoding (unary readUnary_prefix readNat readSigns)

namespace RankHeaderTM

theorem readHeader_prefix {input : List Bool} {H : Header}
    (h : readHeader input = some H) :
    input = unary H.queries ++ H.signs ++ H.circuits := by
  cases hu : ThresholdEncoding.readUnary input with
  | none => simp [readHeader, hu] at h
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    by_cases room : 2 * (n * n) ≤ rest.length
    · simp only [readHeader, hu, bind, Option.bind_some, room, ite_true, Option.some.injEq] at h
      subst H
      rw [readUnary_prefix hu, List.append_assoc, List.take_append_drop]
    · simp [readHeader, hu, room] at h

theorem readHeader_append {input : List Bool} {H : Header}
    (h : readHeader input = some H) (newSuffix : List Bool) :
    readHeader (unary H.queries ++ H.signs ++ newSuffix) =
      some { H with circuits := newSuffix } := by
  have hs := read_header_sign_length h
  rw [List.append_assoc]
  have room : H.signs.length ≤ (H.signs ++ newSuffix).length := by
    rw [List.length_append]
    exact Nat.le_add_right _ _
  simp only [readHeader, ThresholdEncoding.readUnary_encode, bind, Option.bind_some, ← hs, room, ite_true,
    List.take_left, List.drop_left]

end RankHeaderTM

namespace GlobalRankEncoding

/-- Separating the consumed prefix preserves the original sign-table padding.
Appending any binary threshold to that prefix changes only the threshold. -/
theorem rawThresholdPrefix {input : List Bool} {I : Instance} (h : readInstance input = some I) :
    ∃ header suffix : List Bool, input = header ++ suffix ∧ readNat suffix = I.threshold ∧
      ∀ cut, readInstance (header ++ cut) = some { I with threshold := readNat cut } := by
  cases hh : RankHeaderTM.readHeader input with
  | none => simp [readInstance, hh, bind] at h
  | some H =>
    cases hc : ActualRankEncoding.readCircuit H.queries H.circuits with
    | none => simp [readInstance, hh, hc, bind] at h
    | some data =>
      obtain ⟨out, suffix⟩ := data
      simp only [readInstance, hh, hc, bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst I
      refine ⟨unary H.queries ++ H.signs ++ ActualRankEncoding.encodeCircuit out, suffix, ?_, rfl,
        fun cut => ?_⟩
      · simp only [RankHeaderTM.readHeader_prefix hh, ActualRankEncoding.readCircuit_prefix hc, List.append_assoc]
      · rw [List.append_assoc (unary H.queries ++ H.signs), readInstance,
          RankHeaderTM.readHeader_append hh]
        simp [bind]

end GlobalRankEncoding

namespace ActualRankEncoding

/-- The exact split used by the timed parser, with the original sign bits. -/
theorem rawThresholdLayout {input : List Bool} {I : Instance} (h : readInstance input = some I) :
    ∃ signs suffix : List Bool,
      let fields := encodeFields (fun i => encodeCircuit (I.localCircuit i)) ++ encodeCircuit I.outputCircuit
      let header := unary I.queries ++ signs ++ fields
      RankHeaderTM.readHeader input = some ⟨I.queries, signs, fields ++ suffix⟩ ∧
        input = header ++ suffix ∧ readNat suffix = I.threshold ∧
        ∀ cut, readInstance (header ++ cut) = some { I with threshold := readNat cut } := by
  obtain ⟨signs, suffix, hraw, hsigns, hsuffix⟩ := RankInstanceTM.decoded_layout h
  let fields := encodeFields (fun i => encodeCircuit (I.localCircuit i))
  let front := unary I.queries ++ signs
  refine ⟨signs, suffix, hraw, ?_, hsuffix, fun cut => ?_⟩
  · have hp := RankHeaderTM.readHeader_prefix hraw
    simpa only [List.append_assoc] using hp
  · have hc := RankHeaderTM.readHeader_append hraw ((fields ++ encodeCircuit I.outputCircuit) ++ cut)
    change readInstance ((front ++ (fields ++ encodeCircuit I.outputCircuit)) ++ cut) = _
    rw [List.append_assoc front, ← RankHeaderTM.read_with_header_eq, RankHeaderTM.readWithHeader, hc]
    have hfields := readFields_encode (fun _ => encodeCircuit) (fun (i : Fin I.queries) => readCircuit i.val)
      I.localCircuit (fun i rest => readCircuit_encode (I.localCircuit i) rest) (encodeCircuit I.outputCircuit ++ cut)
    simp only [bind, Option.bind_some, List.append_assoc, fields, hfields, readCircuit_encode, hsigns, Option.pure_def]

theorem rawThresholdPrefix {input : List Bool} {I : Instance} (h : readInstance input = some I) :
    ∃ header suffix : List Bool, input = header ++ suffix ∧ readNat suffix = I.threshold ∧
      ∀ cut, readInstance (header ++ cut) = some { I with threshold := readNat cut } := by
  obtain ⟨signs, suffix, _, hsplit, hsuffix, hread⟩ := rawThresholdLayout h
  exact ⟨_, suffix, hsplit, hsuffix, hread⟩

end ActualRankEncoding

end NPOracle
