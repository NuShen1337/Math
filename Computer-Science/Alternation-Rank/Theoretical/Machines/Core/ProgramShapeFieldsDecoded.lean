import Theoretical.Machines.Core.ProgramShapeFieldsTM
import Theoretical.Rank.RankHeaderTM

namespace NPOracle.ProgramShapeFieldsTM

open Turing StateTransition ThresholdEncoding SATQueryCertificate SATQueryCertificate.ProgramRank

private theorem program_prefix {raw program suffix : List Bool} (parsed : readProgram raw = some (program,suffix)) :
    raw = encodeProgram program++suffix := by
  unfold readProgram at parsed
  cases h : readUnary raw with
  | none => simp [h] at parsed
  | some pair =>
    obtain ⟨n,rest⟩ := pair
    by_cases fits : n ≤ rest.length
    · simp [h,fits] at parsed
      obtain ⟨rfl,rfl⟩ := parsed
      rw [readUnary_prefix h,encodeProgram,List.length_take_of_le fits,List.append_assoc,List.take_append_drop]
    · simp [h,fits] at parsed

private theorem programs_prefix {n : Nat} {raw suffix : List Bool} {program : Fin n → List Bool}
    (parsed : ActualRankEncoding.readFields (fun _ : Fin n => readProgram) raw = some (program,suffix)) :
    ∃ prior : List (List Bool), prior.length = n ∧ raw = prior.flatMap encodeProgram ++ suffix := by
  induction n generalizing raw suffix with
  | zero =>
    simp [ActualRankEncoding.readFields] at parsed
    exact ⟨[],rfl,parsed.2⟩
  | succ n ih =>
    cases h : readProgram raw with
    | none => simp [ActualRankEncoding.readFields,h] at parsed
    | some first =>
      obtain ⟨p,rest⟩ := first
      cases tail : ActualRankEncoding.readFields (fun _ : Fin n => readProgram) rest with
      | none => simp [ActualRankEncoding.readFields,h,tail] at parsed
      | some more =>
        obtain ⟨next,after⟩ := more
        simp [ActualRankEncoding.readFields,h,tail] at parsed
        obtain ⟨rfl,rfl⟩ := parsed
        obtain ⟨others,len,shape⟩ := ih tail
        exact ⟨p::others,by simp [len],by simp only [program_prefix h,shape,List.flatMap_cons,List.append_assoc]⟩

theorem trueFields_eq (n : Nat) : trueFields 0 n = ActualRankEncoding.encodeFields
    (fun i : Fin n => ActualRankEncoding.encodeCircuit (BooleanCircuit.constant i.val true)) := by
  have enumeration : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  simp only [trueFields,ActualRankEncoding.encodeFields]
  rw [enumeration,List.flatMap_map]
  apply congrArg (fun f : Fin n → List Bool => (List.finRange n).flatMap f)
  funext i
  rw [Nat.zero_add]

theorem run_decoded_fields {n : Nat} {raw suffix : List Bool} {programs : Fin n → List Bool}
    (parsed : ActualRankEncoding.readFields (fun _ : Fin n => readProgram) raw = some (programs,suffix)) (front : List Bool) :
    Nonempty (EvalsToInTime machine.step (start n raw front) (some (final n (front++trueFields 0 n++suffix)))
      (timeBound n raw.length front.length)) := by
  obtain ⟨prior,len,bytes⟩ := programs_prefix parsed
  rw [bytes,← len]
  exact run_shape_fields prior front suffix

/-- The raw witness-shape encoding keeps the input's sign padding and the
original output and threshold fields. Its decoded local circuits are
constant true, regardless of the source SAT programs. -/
theorem decoded_shape {raw : List Bool} {I : ProgramRank.Instance} {h : RankHeaderTM.Header}
    (parsed : ProgramRank.readInstance raw = some I) (headed : RankHeaderTM.readHeader raw = some h) :
    ∃ suffix, let front := unary h.queries ++ h.signs
      Nonempty (EvalsToInTime machine.step (start h.queries h.circuits front)
        (some (final h.queries (front++trueFields 0 h.queries++suffix))) (timeBound h.queries h.circuits.length front.length)) ∧
      ActualRankEncoding.readInstance (front++trueFields 0 h.queries++suffix) = some (witnessShape I) := by
  have len := RankHeaderTM.read_header_sign_length headed
  unfold ProgramRank.readInstance at parsed
  simp only [headed,bind,Option.bind_some] at parsed
  cases programs : ActualRankEncoding.readFields (fun _ : Fin h.queries => readProgram) h.circuits with
  | none => simp [programs] at parsed
  | some coded =>
    obtain ⟨localFields,suffix⟩ := coded
    cases circuit : ActualRankEncoding.readCircuit h.queries suffix with
    | none => simp [programs,circuit] at parsed
    | some output =>
      obtain ⟨C,threshold⟩ := output
      simp [programs,circuit] at parsed
      subst I
      refine ⟨suffix,run_decoded_fields programs _,?_⟩
      let n := h.queries
      let f := trueFields 0 n
      have reader : RankHeaderTM.readHeader ((unary n++h.signs)++f++suffix) = some ⟨n,h.signs,f++suffix⟩ := by
        have fit : h.signs.length ≤ (h.signs++(f++suffix)).length := by simp
        simp only [RankHeaderTM.readHeader,List.append_assoc,readUnary_encode,bind,Option.bind_some,
          ← len,ite_eq_left fit,List.take_left,List.drop_append_length,n]
      rw [← RankHeaderTM.read_with_header_eq]
      unfold RankHeaderTM.readWithHeader
      change (RankHeaderTM.readHeader ((unary n++h.signs)++f++suffix)).bind _ = _
      rw [reader]
      simp only [Option.bind_some]
      have fields := ActualRankEncoding.readFields_encode (fun _ => ActualRankEncoding.encodeCircuit)
        (fun i : Fin n => ActualRankEncoding.readCircuit i.val) (fun i => BooleanCircuit.constant i.val true)
        (fun _ _ => ActualRankEncoding.readCircuit_encode _ _) suffix
      have fRead : ActualRankEncoding.readFields (fun i : Fin n => ActualRankEncoding.readCircuit i.val)
          (f++suffix) = some ((fun i : Fin n => BooleanCircuit.constant i.val true),suffix) := by
        rw [show f = _ from trueFields_eq n]
        exact fields
      change (ActualRankEncoding.readFields (fun i : Fin n => ActualRankEncoding.readCircuit i.val)
        (f++suffix)).bind _ = _
      rw [fRead,Option.bind_some,circuit]
      rfl

end NPOracle.ProgramShapeFieldsTM
