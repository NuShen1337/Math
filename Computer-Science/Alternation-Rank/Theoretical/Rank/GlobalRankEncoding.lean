import Theoretical.Rank.GlobalRankEncodingModel
import Theoretical.Rank.RankHeaderTM
import Theoretical.Rank.ActualRankEncoding

namespace NPOracle.GlobalRankEncoding

open ThresholdEncoding (unary readUnary readUnary_encode readSigns encodeSigns encodeSigns_length readSigns_encode encodeNat readNat_encode)

@[simp] theorem system_top (I : Instance) : (toActual I).system = topSystem I.queries := by
  funext i p
  simp [ActualRankEncoding.Instance.system, toActual, topSystem]

theorem accepts_iff (I : Instance) : ActualRankEncoding.Accepts (toActual I) ↔ Accepts I := by
  unfold ActualRankEncoding.Accepts Accepts
  rw [system_top]
  change Respects I.signs.graph (topSystem I.queries) ∧ _ ↔ _
  exact and_iff_right (fun _ _ _ _ _ => trivial)

theorem trueField_code (n : Nat) : trueField n = ActualRankEncoding.encodeCircuit (BooleanCircuit.constant n true) := by
  unfold trueField ActualRankEncoding.encodeCircuit ActualRankEncoding.encodeFields
  change [true, false] ++ unary n ++ [false, false, true] =
    unary 1 ++ unary n ++ (List.finRange 1).flatMap (fun _ => [false, false, true])
  rfl

@[simp] theorem trueField_length (n : Nat) : (trueField n).length = n + 6 := by simp [trueField]

theorem trueFields_succ (first count : Nat) :
    trueFields first (count + 1) = trueField first ++ trueFields (first + 1) count := by
  simp only [trueFields, List.finRange_succ, List.flatMap_cons, List.flatMap_map, Fin.val_succ]
  change trueField first ++ (List.finRange count).flatMap (fun i => trueField (first + (i.val + 1))) = _
  congr 1
  simp only [Nat.add_assoc, Nat.add_comm 1]

private theorem trueFields_code (n : Nat) :
    trueFields 0 n = ActualRankEncoding.encodeFields (fun i : Fin n => ActualRankEncoding.encodeCircuit
      (BooleanCircuit.constant i.val true)) := by
  simp only [trueFields, Nat.zero_add, trueField_code, ActualRankEncoding.encodeFields]

theorem trueFields_length (first count : Nat) : (trueFields first count).length ≤ count * (first + count + 6) := by
  have sum_bound (indices : List (Fin count)) :
      (indices.flatMap (fun i => trueField (first + i.val))).length ≤ indices.length * (first + count + 6) := by
    induction indices with
    | nil => simp
    | cons i tail ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul, trueField_length]
      exact (Nat.add_le_add (by have := i.isLt; omega) ih).trans_eq (Nat.add_comm _ _)
  simpa only [trueFields, List.length_finRange] using sum_bound (List.finRange count)

private theorem header_encode (n : Nat) (signs suffix : List Bool) (h : signs.length = 2 * (n * n)) :
    RankHeaderTM.readHeader (unary n ++ signs ++ suffix) = some ⟨n, signs, suffix⟩ := by
  have fits : signs.length ≤ (signs ++ suffix).length := by simp
  simp only [RankHeaderTM.readHeader, List.append_assoc, readUnary_encode, bind, Option.bind_some,
    ← h, ite_eq_left fits, List.take_left, List.drop_append_length]

theorem readInstance_encode (I : Instance) : readInstance (encodeInstance I) = some I := by
  have he : RankHeaderTM.readHeader (encodeInstance I) =
      some ⟨I.queries, encodeSigns I.signs, ActualRankEncoding.encodeCircuit I.outputCircuit ++ encodeNat I.threshold⟩ := by
    simpa only [encodeInstance, List.append_assoc] using
      header_encode I.queries (encodeSigns I.signs) (ActualRankEncoding.encodeCircuit I.outputCircuit ++ encodeNat I.threshold)
        (encodeSigns_length I.signs)
  have signed : readSigns I.queries (encodeSigns I.signs) = I.signs := by
    simpa only [List.append_nil] using readSigns_encode I.signs []
  simp only [readInstance, he, bind, Option.bind_some, ActualRankEncoding.readCircuit_encode, signed,
    readNat_encode, Option.pure_def]

private theorem readHeader_expanded (h : RankHeaderTM.Header) (hw : h.signs.length = 2 * (h.queries * h.queries)) :
    RankHeaderTM.readHeader (expandedHeader h) = some ⟨h.queries, h.signs, trueFields 0 h.queries ++ h.circuits⟩ := by
  simpa only [expandedHeader, List.append_assoc] using
    header_encode h.queries h.signs (trueFields 0 h.queries ++ h.circuits) hw

theorem expand_read (bits : List Bool) : ActualRankEncoding.readInstance (expand bits) = (readInstance bits).map toActual := by
  rw [← RankHeaderTM.read_with_header_eq]
  cases header : RankHeaderTM.readHeader bits with
  | none =>
    have empty : RankHeaderTM.readHeader [] = none := rfl
    simp only [expand, header, Option.map_none, Option.getD_none, RankHeaderTM.readWithHeader, readInstance,
      empty, bind, Option.bind_none]
  | some h =>
    have eh := readHeader_expanded h (RankHeaderTM.read_header_sign_length header)
    have fields := ActualRankEncoding.readFields_encode (fun _ => ActualRankEncoding.encodeCircuit)
      (fun (i : Fin h.queries) => ActualRankEncoding.readCircuit i.val) (fun i => BooleanCircuit.constant i.val true)
      (fun _ => ActualRankEncoding.readCircuit_encode _) h.circuits
    rw [← trueFields_code] at fields
    simp only [expand, header, Option.map_some, Option.getD_some, RankHeaderTM.readWithHeader, eh, bind,
      Option.bind_some, fields, readInstance]
    cases ho : ActualRankEncoding.readCircuit h.queries h.circuits with
    | none => rfl
    | some out => obtain ⟨C, tail⟩ := out; rfl

theorem expand_correct (bits : List Bool) : ActualRankEncoding.Language (expand bits) ↔ Language bits := by
  unfold ActualRankEncoding.Language Language
  rw [expand_read]
  cases h : readInstance bits <;> simp [accepts_iff]

theorem check_expand (input witness : List Bool) :
    ActualRankEncoding.checkEncoding (expand input) witness = checkEncoding input witness := by
  unfold ActualRankEncoding.checkEncoding checkEncoding
  rw [expand_read]
  cases h : readInstance input with
  | none => rfl
  | some I =>
    have signs : ActualRankEncoding.respectsBit (toActual I) = true := by
      rw [ActualRankEncoding.respectsBit_correct, system_top]
      exact fun _ _ _ _ _ => trivial
    have cert : ActualRankEncoding.certifiedBit (toActual I) = fun _ => true := by
      funext v
      rw [ActualRankEncoding.certifiedBit_correct, system_top]
      exact fun _ _ _ => trivial
    change ActualRankEncoding.checkInstance (toActual I) witness = _
    simp only [ActualRankEncoding.checkInstance, signs, ite_true, cert]
    rfl

theorem expandedHeader_length {bits : List Bool} {h : RankHeaderTM.Header} (hr : RankHeaderTM.readHeader bits = some h) :
    (expandedHeader h).length ≤ lengthBound bits.length := by
  have count := (RankHeaderTM.read_header_success hr).2
  have preserved : h.queries + 1 + h.signs.length + h.circuits.length = bits.length := by
    unfold RankHeaderTM.readHeader at hr
    cases hu : readUnary bits with
    | none => simp [hu] at hr
    | some pair =>
      obtain ⟨n, rest⟩ := pair
      by_cases fits : 2 * (n * n) ≤ rest.length
      · simp only [hu, bind, Option.bind_some, fits, ite_true, Option.some.injEq] at hr
        subst h
        simp only [List.length_take_of_le fits, List.length_drop]
        have len := ThresholdEncoding.readUnary_length hu
        omega
      · simp [hu, fits] at hr
  have localBound := trueFields_length 0 h.queries
  simp only [Nat.zero_add] at localBound
  have q : h.queries ≤ h.queries * h.queries := Nat.le_mul_self _
  unfold expandedHeader lengthBound
  simp only [List.length_append, ThresholdEncoding.unary_length]
  rw [Nat.mul_add] at localBound
  omega

theorem expand_length (bits : List Bool) : (expand bits).length ≤ lengthBound bits.length := by
  unfold expand
  cases hr : RankHeaderTM.readHeader bits with
  | none => exact Nat.zero_le _
  | some h => exact expandedHeader_length hr

end NPOracle.GlobalRankEncoding
