import Theoretical.Rank.ActualRankEncodingModel
import Theoretical.Machines.Circuits.BooleanCircuit
import Theoretical.Machines.Core.EncodedRankVerifier

namespace NPOracle.ActualRankEncoding

open ThresholdEncoding (unary readUnary readUnary_encode readUnary_length unary_length encodeNat encodeNat_length readNat_encode
  encodeFormula formula_lengths readFormula_encode encodeSigns_length readSigns_encode checkWitness_iff checkWitness_length)

theorem readFields_encode {m : Nat} {A : Fin m → Type} (encode : (i : Fin m) → A i → List Bool)
    (read : (i : Fin m) → List Bool → Option (A i × List Bool)) (f : (i : Fin m) → A i)
    (h : ∀ i suffix, read i (encode i (f i) ++ suffix) = some (f i, suffix)) (suffix : List Bool) :
    readFields read (encodeFields (fun i => encode i (f i)) ++ suffix) = some (f, suffix) := by
  induction m generalizing suffix with
  | zero =>
    have hf : f = fun i => i.elim0 := funext fun i => i.elim0
    simp [encodeFields, readFields, hf]
  | succ m ih =>
    have ht := ih (fun (i : Fin m) => encode i.succ) (fun i => read i.succ) (fun i => f i.succ)
      (fun i suffix => h i.succ suffix) suffix
    rw [encodeFields, List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.append_assoc, readFields, h]
    simp only [bind, Option.bind_some]
    change (readFields _ (encodeFields _ ++ suffix)).bind _ = _
    rw [ht, Option.bind_some, Option.pure_def,
      show Fin.cons (f 0) (fun i => f i.succ) = f from Fin.cons_self_tail f]

@[simp] theorem readCircuit_encode {n : Nat} (C : BooleanCircuit n) (suffix : List Bool) :
    readCircuit n (encodeCircuit C ++ suffix) = some (C, suffix) := by
  have hread (i : Fin C.gateCount) (rest : List Bool) :
      ThresholdEncoding.readFormula (n + i.val) ((encodeFormula (C.gate i) ++ rest).length)
        (encodeFormula (C.gate i) ++ rest) = some (C.gate i, rest) :=
    readFormula_encode _ _ ((formula_lengths _).1.trans_le (by simp)) _
  have h := readFields_encode (fun _ => encodeFormula)
    (fun (i : Fin C.gateCount) bits => ThresholdEncoding.readFormula (n + i.val) bits.length bits) C.gate hread suffix
  simp only [encodeCircuit, readCircuit, List.append_assoc, readUnary_encode, bind, Option.bind_some,
    dite_eq_left C.output.isLt, h, Option.pure_def]

theorem readInstance_encode (I : Instance) : readInstance (encodeInstance I) = some I := by
  have hread (i : Fin I.queries) (rest : List Bool) := readCircuit_encode (I.localCircuit i) rest
  have h := readFields_encode (fun _ => encodeCircuit) (fun (i : Fin I.queries) => readCircuit i.val)
    I.localCircuit hread (encodeCircuit I.outputCircuit ++ encodeNat I.threshold)
  have hroom : 2 * (I.queries * I.queries) ≤ (ThresholdEncoding.encodeSigns I.signs ++
      (encodeFields (fun i => encodeCircuit (I.localCircuit i)) ++
        (encodeCircuit I.outputCircuit ++ encodeNat I.threshold))).length := by simp
  simp only [encodeInstance, readInstance, List.append_assoc, readUnary_encode, bind, Option.bind_some,
    ite_eq_left hroom, readSigns_encode, List.drop_left' (encodeSigns_length I.signs), h, readCircuit_encode,
    readNat_encode, Option.pure_def]

theorem encoded_iff (I : Instance) : Language (encodeInstance I) ↔ Accepts I := by
  constructor
  · rintro ⟨J, hJ, h⟩
    rw [readInstance_encode, Option.some.injEq] at hJ
    exact hJ.symm ▸ h
  · exact fun h => ⟨I, readInstance_encode I, h⟩

private theorem all_histories_true {m : Nat} (f : Transcript m → Bool) :
    ((List.finRange (2 ^ m)).all (fun a => f (binaryTranscript m a.val))) = true ↔ ∀ p, f p = true := by
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h p
    simpa [encode_binaryValue p] using h ⟨binaryValue p, binary_bound p⟩
  · intro h i
    exact h _

theorem respectsBit_correct (I : Instance) : respectsBit I = true ↔ Respects I.signs.graph I.system := by
  simp only [respectsBit, List.all_eq_true, List.mem_finRange, true_implies, Respects]
  refine forall_congr' fun i => ?_
  let localCheck (p q : History i) := CertificateVerifier.implies (CertificateVerifier.localTest I.signs i p q)
    (CertificateVerifier.implies ((I.localCircuit i).eval p) ((I.localCircuit i).eval q))
  have he := all_histories_true (fun p : History i => (List.finRange (2 ^ i.val)).all
    (fun b => localCheck p (binaryTranscript i.val b.val)))
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at he
  change (∀ a b : Fin (2 ^ i.val), localCheck (binaryTranscript i.val a.val) (binaryTranscript i.val b.val) = true) ↔ _
  rw [he]
  refine forall_congr' fun p => ?_
  have he' := all_histories_true (localCheck p)
  simp only [List.all_eq_true, List.mem_finRange, true_implies, CertificateVerifier.implies_true,
    CertificateVerifier.local_correct, Instance.system, localCheck] at he' ⊢
  exact he'

theorem certifiedBit_correct (I : Instance) (v : Transcript I.queries) :
    certifiedBit I v = true ↔ Certified I.system v := by
  simp only [certifiedBit, List.all_eq_true, List.mem_finRange, true_implies, CertificateVerifier.implies_true,
    Certified, CertifiedBefore, Instance.system, Fin.isLt]

private theorem checkInstance_iff (I : Instance) :
    (∃ bits, checkInstance I bits = true) ↔ Accepts I := by
  by_cases h : Respects I.signs.graph I.system
  · simp only [checkInstance, (respectsBit_correct I).mpr h, reduceIte, Accepts, h, true_and]
    exact checkWitness_iff I.threshold _ _ _ h _ (certifiedBit_correct I)
  · have hr : respectsBit I ≠ true := fun he => h ((respectsBit_correct I).mp he)
    simp [checkInstance, hr, Accepts, h]

private theorem readInstance_width {bits : List Bool} {I : Instance} (h : readInstance bits = some I) :
    I.queries ≤ bits.length := by
  cases hu : readUnary bits with
  | none => simp [readInstance, hu] at h
  | some p =>
    obtain ⟨n, rest⟩ := p
    have hlen := readUnary_length hu
    by_cases hn : 2 * (n * n) ≤ rest.length
    · cases hl : readFields (fun i : Fin n => readCircuit i.val) (rest.drop (2 * (n * n))) with
      | none => simp only [readInstance, hu, bind, Option.bind_some, ite_eq_left hn, hl, Option.bind_none] at h; cases h
      | some vals =>
        obtain ⟨circuits, afterLocals⟩ := vals
        cases ho : readCircuit n afterLocals with
        | none =>
          simp only [readInstance, hu, bind, Option.bind_some, ite_eq_left hn, hl, ho, Option.bind_none] at h
          cases h
        | some last =>
          obtain ⟨out, thresholdBits⟩ := last
          simp only [readInstance, hu, bind, Option.bind_some, ite_eq_left hn, hl, ho, Option.pure_def,
            Option.some.injEq] at h
          subst I
          dsimp only
          omega
    · simp [readInstance, hu, hn] at h

theorem checkEncoding_sound {input witness : List Bool} (h : checkEncoding input witness = true) : Language input := by
  cases hi : readInstance input with
  | none => simp [checkEncoding, hi] at h
  | some I =>
    refine ⟨I, hi, (checkInstance_iff I).mp ⟨witness, ?_⟩⟩
    simpa only [checkEncoding, hi] using h

theorem checkEncoding_iff (input : List Bool) :
    (∃ witness, witness.length ≤ input.length * 2 ^ input.length ∧ checkEncoding input witness = true) ↔
      Language input := by
  cases hi : readInstance input with
  | none => simp [Language, checkEncoding, hi]
  | some I =>
    simp only [checkEncoding, hi]
    constructor
    · rintro ⟨bits, _, hb⟩
      exact ⟨I, hi, (checkInstance_iff I).mp ⟨bits, hb⟩⟩
    · rintro ⟨J, hJ, h⟩
      rw [hi, Option.some.injEq] at hJ
      subst J
      obtain ⟨bits, hb⟩ := (checkInstance_iff I).mpr h
      have hl := readInstance_width hi
      have hpow := Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) hl
      have hcheck : ThresholdEncoding.checkWitness I.threshold I.signs I.outputCircuit.eval (certifiedBit I) bits = true :=
        by simpa only [checkInstance, (respectsBit_correct I).mpr h.1, reduceIte] using hb
      exact ⟨bits, (checkWitness_length _ _ _ _ _ hcheck).trans (Nat.mul_le_mul hl hpow), hb⟩

theorem ofLastBit_system (I : ThresholdEncoding.Instance) :
    (ofLastBit I).system = FinalOutput.actual (I.formula.eval ·) := by
  funext i p
  induction i using Fin.lastCases with
  | last => simp [Instance.system, ofLastBit, FinalOutput.actual]
  | cast i => simp [Instance.system, ofLastBit, FinalOutput.actual]

theorem ofLastBit_correct (I : ThresholdEncoding.Instance) (h : I.lastBit = true) :
    Accepts (ofLastBit I) ↔ ThresholdEncoding.Accepts I := by
  unfold Accepts ThresholdEncoding.Accepts
  rw [ite_eq_left h, ofLastBit_system]
  change (Respects (FinalOutput.extendSigns I.signs).graph (FinalOutput.actual (I.formula.eval ·)) ∧
      RankAtLeast (FinalOutput.extendSigns I.signs).graph (BooleanCircuit.projection (Fin.last I.queries)).eval
        (FinalOutput.actual (I.formula.eval ·)) I.threshold) ↔ _
  rw [FinalOutput.extendSigns_graph, and_iff_right FinalOutput.actual_respects]
  rfl

private theorem encodeFields_length_le {m : Nat} (field : Fin m → List Bool) (b : Nat)
    (h : ∀ i, (field i).length ≤ b) : (encodeFields field).length ≤ m * b := by
  unfold encodeFields
  calc
    _ ≤ (List.finRange m).length * b := by
      generalize List.finRange m = ids
      induction ids with
      | nil => simp
      | cons i ids ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have hi := h i
        omega
    _ = m * b := by rw [List.length_finRange]

theorem encodeOfFormula_length {n : Nat} (p : UnboundedFormula (Fin n)) :
    (encodeCircuit (BooleanCircuit.ofFormula p)).length = n + 3 + (encodeFormula p).length := by
  have hf : (fun i : Fin 1 => encodeFormula ((BooleanCircuit.ofFormula p).gate i)) =
      fun _ => encodeFormula p := by
    funext i
    obtain rfl : i = 0 := Fin.eq_zero i
    rfl
  unfold encodeCircuit encodeFields
  change (unary 1 ++ unary n ++ (List.finRange 1).flatMap
    (fun i : Fin 1 => encodeFormula ((BooleanCircuit.ofFormula p).gate i))).length = _
  rw [hf]
  simp [List.finRange_succ]
  omega

private theorem encodeConstant_length (n : Nat) (b : Bool) :
    (encodeCircuit (BooleanCircuit.constant n b)).length = n + 6 := by
  rw [BooleanCircuit.constant, encodeOfFormula_length]
  rfl

private theorem encodeProjection_length {n : Nat} (i : Fin n) :
    (encodeCircuit (BooleanCircuit.projection i)).length = i.val + 2 := by
  simp [encodeCircuit, encodeFields, BooleanCircuit.projection]
  omega

theorem ofLastBit_length (I : ThresholdEncoding.Instance) :
    (encodeInstance (ofLastBit I)).length ≤ lastBitEncodingBound I.queries I.formula.size I.threshold.size := by
  let earlier (i : Fin I.queries) := encodeCircuit (BooleanCircuit.constant i.val true)
  have he : (encodeFields earlier).length ≤ I.queries * (I.queries + 6) := by
    apply encodeFields_length_le
    intro i
    have hi := i.isLt
    change (encodeCircuit (BooleanCircuit.constant i.val true)).length ≤ _
    rw [encodeConstant_length]
    omega
  have hl : encodeFields (fun i => encodeCircuit ((ofLastBit I).localCircuit i)) =
      encodeFields earlier ++ encodeCircuit (BooleanCircuit.ofFormula I.formula) := by
    unfold encodeFields
    change (List.finRange (I.queries + 1)).flatMap _ = _
    rw [List.finRange_succ_last]
    simp [ofLastBit, earlier, List.flatMap_append, List.flatMap_map]
  have hf := (formula_lengths I.formula).2
  unfold encodeInstance
  rw [hl]
  simp only [ofLastBit, lastBitEncodingBound, List.length_append, unary_length, encodeSigns_length,
    encodeOfFormula_length, encodeProjection_length, Fin.val_last, encodeNat_length]
  omega

end NPOracle.ActualRankEncoding
