import Theoretical.Machines.SAT.SATProgramFieldDecisionTM
import Theoretical.Machines.SAT.SATProgramRankChecker
import Theoretical.Rank.EncodingConsumption

namespace NPOracle.SATQueryCertificate.ProgramRank

open Turing StateTransition ThresholdEncoding

private theorem header_size {raw : List Bool} {header : RankHeaderTM.Header}
    (decoded : RankHeaderTM.readHeader raw = some header) :
    header.queries ≤ raw.length ∧ header.circuits.length ≤ raw.length := by
  unfold RankHeaderTM.readHeader at decoded
  cases width : readUnary raw with
  | none => simp [width] at decoded
  | some pair =>
    obtain ⟨n,suffix⟩ := pair
    have len := readUnary_length width
    by_cases fits : 2*(n*n) ≤ suffix.length
    · simp [width,fits] at decoded
      subst header
      simp only [List.length_drop]
      omega
    · simp [width,fits] at decoded

private theorem monotone_eval (p : Polynomial Nat) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b h
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add (hp h) (hq h)
  | monomial n c =>
    intro a b h
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

theorem selected_raw_program {raw : List Bool} {I : Instance}
    (parsed : readInstance raw = some I) (i : Fin I.queries) :
    ∃ header suffix, RankHeaderTM.readHeader raw = some header ∧ header.queries = I.queries ∧
      SATProgramFrameTM.select i.val header.circuits = some (I.localProgram i,suffix) := by
  cases headed : RankHeaderTM.readHeader raw with
  | none => simp [readInstance,headed] at parsed
  | some header =>
    cases fields : ActualRankEncoding.readFields (fun _ : Fin header.queries => readProgram) header.circuits with
    | none => simp [readInstance,headed,fields] at parsed
    | some pair =>
      obtain ⟨programs,suffix⟩ := pair
      cases parsedOutput : ActualRankEncoding.readCircuit header.queries suffix with
      | none => simp [readInstance,headed,fields,parsedOutput] at parsed
      | some pair =>
        obtain ⟨output,threshold⟩ := pair
        simp [readInstance,headed,fields,parsedOutput] at parsed
        subst I
        obtain ⟨rest,select⟩ := SATProgramFrameTM.select_decoded_field fields i
        exact ⟨header,rest,rfl,rfl,select⟩

/-- On the actual field stream exposed by the rank header decoder, one
finite machine locates the selected program and decides its query for the
current history. The clock is expressed in the original rank word size. -/
theorem run_local_field (G : Generator) {raw : List Bool} {I : Instance}
    (parsed : readInstance raw = some I) (i : Fin I.queries) (h : History i) :
    ∃ header suffix, RankHeaderTM.readHeader raw = some header ∧
      ∃ c : SATProgramFieldDecisionTM.Cfg G,
        Nonempty (EvalsToInTime (SATProgramFieldDecisionTM.machine G).step
          (SATProgramFieldDecisionTM.start G header.circuits (List.ofFn h) i.val) (some c)
          (5*raw.length+6+2^(SATGeneratedDecisionTM.exponent G).eval (3*raw.length+1))) ∧
        c.l = none ∧ c.stk (.inl .source) = suffix ∧ c.stk (.inr (.inr .answer)) = [localBit G I i h] := by
  obtain ⟨header,suffix,decoded,queries,selected⟩ := selected_raw_program parsed i
  obtain ⟨width,size⟩ := header_size decoded
  obtain ⟨c,⟨run⟩,halt,rest,out⟩ := SATProgramFieldDecisionTM.run_selected_decision
    G i.val header.circuits (I.localProgram i) suffix (List.ofFn h) selected
  have historyLen : (List.ofFn h).length ≤ raw.length := by
    rw [List.length_ofFn]
    exact i.isLt.le.trans (queries ▸ width)
  have frameLen := raw_local_frame_length parsed i h
  have evaluate : 2^(SATGeneratedDecisionTM.exponent G).eval (frame (I.localProgram i) (List.ofFn h)).length ≤
      2^(SATGeneratedDecisionTM.exponent G).eval (3*raw.length+1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (monotone_eval (SATGeneratedDecisionTM.exponent G) frameLen)
  have bound : SATProgramFrameTM.timeBound header.circuits (List.ofFn h) +
      2^(SATGeneratedDecisionTM.exponent G).eval (frame (I.localProgram i) (List.ofFn h)).length +2 ≤
      5*raw.length+6+2^(SATGeneratedDecisionTM.exponent G).eval (3*raw.length+1) := by
    unfold SATProgramFrameTM.timeBound
    omega
  exact ⟨header,suffix,decoded,c,⟨⟨run.toEvalsTo,run.steps_le_m.trans bound⟩⟩,halt,rest,out⟩

end NPOracle.SATQueryCertificate.ProgramRank
