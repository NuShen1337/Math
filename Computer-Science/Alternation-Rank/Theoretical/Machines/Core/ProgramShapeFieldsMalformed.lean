import Theoretical.Machines.Core.ProgramShapeFieldsTM

namespace NPOracle.ProgramShapeFieldsTM

open Turing StateTransition ThresholdEncoding SATQueryCertificate.ProgramRank

private abbrev step := TM2.step instructions
private abbrev Runs (a b : Cfg) (n : Nat) := Nonempty (EvalsToInTime step a (some b) n)
private abbrev Rejects (a : Cfg) (n : Nat) := ∃ b, Runs a b n ∧ b.l = none ∧ b.var.okay = false

private theorem one {a b : Cfg} (h : step a = some b) : Runs a b 1 := ⟨⟨⟨1,h⟩,le_rfl⟩⟩

private theorem follow {a b c : Cfg} {m n : Nat} (h : Runs a b m) (g : Runs b c n) : Runs a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans step m n a b (some c) h g⟩

private theorem widen {a b : Cfg} {m n : Nat} (h : Runs a b m) (le : m ≤ n) : Runs a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

local macro "bad_field_step" : tactic =>
  `(tactic| simp [step,TM2.step,TM2.stepAux,instructions,jump,reject,pushBits,config,ready,bank,
      Function.update,Option.isSome,Option.getD] <;> congr <;> funext k <;> cases k <;> rfl)

private theorem length_true (s : Tapes) :
    step (ready .length {s with source := true::s.source}) = some (ready .length {s with length := ()::s.length}) := by
  bad_field_step

private theorem length_missing (s : Tapes) :
    step (ready .length {s with source := []}) = some (config none {} {s with source := []}) := by bad_field_step

private theorem short_bit (s : Tapes) (b : Bool) :
    step (ready .skip {s with source := b::s.source,length := ()::s.length}) = some (ready .skip s) := by bad_field_step

private theorem short_missing (s : Tapes) :
    step (ready .skip {s with source := [],length := ()::s.length}) = some (config none {} {s with source := []}) := by
  bad_field_step

private theorem missing_length (s : Tapes) (raw : List Bool) (bad : readUnary raw = none) :
    Rejects (ready .length {s with source := raw}) (raw.length+1) := by
  induction raw generalizing s with
  | nil => exact ⟨_,one (length_missing s),rfl,rfl⟩
  | cons b raw ih =>
    cases b with
    | false => cases bad
    | true =>
      have sub : readUnary raw = none := by
        cases read : readUnary raw with
        | none => rfl
        | some r => simp [readUnary,read] at bad
      obtain ⟨c,run,halt,out⟩ := ih {s with length := ()::s.length} sub
      refine ⟨c,?_,halt,out⟩
      simpa only [List.length_cons,Nat.add_comm 1 (raw.length+1)] using follow (one (length_true {s with source := raw})) run

private theorem missing_body (s : Tapes) (raw : List Bool) (n : Nat) (short : raw.length < n) :
    Rejects (ready .skip {s with source := raw,length := List.replicate n ()}) (raw.length+1) := by
  induction raw generalizing n with
  | nil => cases n with
    | zero => cases short
    | succ n => exact ⟨_,one (short_missing {s with length := List.replicate n ()}),rfl,rfl⟩
  | cons b raw ih =>
    cases n with
    | zero => cases short
    | succ n =>
      obtain ⟨c,run,halt,out⟩ := ih n (by simp at short; omega)
      refine ⟨c,?_,halt,out⟩
      simpa only [List.length_cons,List.replicate_succ,Nat.add_comm 1 (raw.length+1)] using
        follow (one (short_bit {s with source := raw,length := List.replicate n ()} b)) run

theorem run_bad_first (s : Tapes) (raw : List Bool) (h : readProgram raw = none) :
    Rejects (ready .next {s with source := raw,length := [],remaining := ()::s.remaining}) (raw.length+2) := by
  have begin : step (ready .next {s with source := raw,length := [],remaining := ()::s.remaining}) =
      some (ready .length {s with source := raw,length := []}) := by bad_field_step
  cases read : readUnary raw with
  | none =>
    obtain ⟨c,run,halt,out⟩ := missing_length {s with length := []} raw read
    refine ⟨c,?_,halt,out⟩
    simpa only [Nat.add_comm 1 (raw.length+1),Nat.add_assoc] using follow (one begin) run
  | some pair =>
    obtain ⟨n,rest⟩ := pair
    have short : rest.length < n := by
      by_contra! len
      simp [readProgram,read,len] at h
    have head := run_length {s with source := rest,length := []} n
    simp only [List.append_nil] at head
    have bytes := readUnary_prefix read
    rw [← bytes] at head
    obtain ⟨c,run,halt,out⟩ := missing_body s rest n short
    have size := readUnary_length read
    exact ⟨c,widen (follow (follow (one begin) head) run) (by omega),halt,out⟩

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

private theorem locate_bad (n : Nat) (raw : List Bool)
    (bad : ActualRankEncoding.readFields (fun _ : Fin n => readProgram) raw = none) :
    ∃ good : List (List Bool), ∃ tail : List Bool, ∃ rest : Nat, good.length+rest+1=n ∧
      raw = good.flatMap encodeProgram++tail ∧ readProgram tail = none := by
  induction n generalizing raw with
  | zero => cases bad
  | succ n ih =>
    cases field : readProgram raw with
    | none => exact ⟨[],raw,n,by simp,rfl,field⟩
    | some pair =>
      obtain ⟨p,rest⟩ := pair
      cases h : ActualRankEncoding.readFields (fun _ : Fin n => readProgram) rest with
      | none =>
        obtain ⟨prior,tail,l,arity,bytes,fail⟩ := ih rest h
        exact ⟨p::prior,tail,l,by simp; omega,by simp only [program_prefix field,bytes,List.flatMap_cons,List.append_assoc],fail⟩
      | some next => simp [ActualRankEncoding.readFields,field,h] at bad

/-- A missing delimiter or truncated local SAT program body is rejected
by the actual wire transducer, before its shape output can be used. -/
theorem run_bad_fields (n : Nat) (raw front : List Bool)
    (bad : ActualRankEncoding.readFields (fun _ : Fin n => readProgram) raw = none) :
    ∃ c, Nonempty (EvalsToInTime machine.step (start n raw front) (some c) (timeBound n raw.length front.length)) ∧
      c.l = none ∧ c.var.okay = false := by
  obtain ⟨good,tail,rest,arity,bytes,invalid⟩ := locate_bad n raw bad
  let acc := (trueFields 0 good.length).reverse++front.reverse
  let prior := good.flatMap encodeProgram
  have scanned := run_fields_with_remaining good 0 n (rest+1) (by omega) tail front.reverse
  simp only [Nat.zero_add,← Nat.add_assoc,arity] at scanned
  have scanned' : Runs (start n raw front)
      (ready .next {source := tail, remaining := List.replicate (rest+1) (), arity := List.replicate good.length (), backward := acc})
      (3*prior.length+good.length*(2*n+6)) := by
    rw [bytes]
    exact scanned
  obtain ⟨c,ran,halt,reject⟩ := run_bad_first
    {remaining := List.replicate rest (), arity := List.replicate good.length (), backward := acc} tail invalid
  have rawLen : raw.length = prior.length+tail.length := by rw [bytes,List.length_append]
  have bound : 3*prior.length+good.length*(2*n+6)+(tail.length+2) ≤ timeBound n raw.length front.length := by
    unfold timeBound
    have count : good.length ≤ n := by omega
    have cost := Nat.mul_le_mul_right (2*n+6) count
    nlinarith
  exact ⟨c,widen (follow scanned' ran) bound,halt,reject⟩

end NPOracle.ProgramShapeFieldsTM
