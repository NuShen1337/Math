import Theoretical.Machines.SAT.SATProgramRankModel
import Theoretical.Machines.SAT.SATQueryCertificate
import Theoretical.Rank.ActualRankEncoding

namespace NPOracle.SATQueryCertificate.ProgramRank

open Turing ThresholdEncoding

@[simp] theorem read_program (program suffix : List Bool) :
    readProgram (encodeProgram program ++ suffix) = some (program,suffix) := by
  simp [encodeProgram,readProgram,List.append_assoc]

private theorem header (n : Nat) (signs suffix : List Bool) (len : signs.length = 2*(n*n)) :
    RankHeaderTM.readHeader (unary n ++ signs ++ suffix) = some ⟨n,signs,suffix⟩ := by
  have fits : signs.length ≤ (signs ++ suffix).length := by simp
  simp only [RankHeaderTM.readHeader,List.append_assoc,readUnary_encode,bind,Option.bind_some,
    ← len,ite_eq_left fits,List.take_left,List.drop_append_length]

theorem read_encode_instance (I : Instance) : readInstance (encodeInstance I) = some I := by
  have fields := ActualRankEncoding.readFields_encode (fun _ => encodeProgram)
    (fun _ : Fin I.queries => readProgram) I.localProgram (fun i tail => read_program (I.localProgram i) tail)
    (ActualRankEncoding.encodeCircuit I.outputCircuit ++ encodeNat I.threshold)
  have parsedHeader := header I.queries (encodeSigns I.signs)
    (ActualRankEncoding.encodeFields (fun i => encodeProgram (I.localProgram i)) ++
      (ActualRankEncoding.encodeCircuit I.outputCircuit ++ encodeNat I.threshold)) (encodeSigns_length I.signs)
  simp only [List.append_assoc] at parsedHeader
  unfold readInstance encodeInstance
  simp only [List.append_assoc]
  rw [parsedHeader]
  simp only [bind,Option.bind_some]
  rw [fields,Option.bind_some,ActualRankEncoding.readCircuit_encode]
  have signs := readSigns_encode I.signs []
  rw [List.append_nil] at signs
  simp [signs]

theorem local_yes (G : Generator) (I : Instance) (i : Fin I.queries) (h : History i) :
    YES G I i h ↔ system G I i h :=
  (generated_yes G (I.localProgram i) (List.ofFn h)).symm

theorem local_no (G : Generator) (I : Instance) (i : Fin I.queries) (h : History i) :
    NO G I i h ↔ ¬ system G I i h :=
  (unsat_iff_verification_runs (localWord G I i h)).symm

/-- Every violation of the signed local monotonicity rule is witnessed by
a YES verification at one history and a NO at the compared history. -/
theorem respects_iff_no_bad_pair (G : Generator) (I : Instance) :
    Respects I.signs.graph (system G I) ↔
      ¬ ∃ i p q, LocalLE I.signs.graph i p q ∧ YES G I i p ∧ NO G I i q := by
  simp only [local_yes,local_no]
  constructor
  · intro h
    rintro ⟨i,p,q,ord,yes,no⟩
    exact no (h i p q ord yes)
  · intro h i p q ord yes
    classical
    by_contra no
    exact h ⟨i,p,q,ord,yes,no⟩

/-- For a respected instance the exact threshold certificate consists of the
compatible alternating chain and a checked SAT witness at each claimed YES. -/
theorem accepts_iff_trajectory_certificates (G : Generator) (I : Instance) :
    Accepts G I ↔
      (¬ ∃ i p q, LocalLE I.signs.graph i p q ∧ YES G I i p ∧ NO G I i q) ∧
      ∃ v : Fin (I.threshold+1) → Transcript I.queries,
        v 0 = zeroTranscript I.queries ∧ Alternates I.outputCircuit.eval v ∧
        TranscriptChain I.signs.graph v ∧ ∀ a i, v a i = true → YES G I i (history (v a) i) := by
  rw [← respects_iff_no_bad_pair]
  unfold Accepts
  apply and_congr_right
  intro correct
  rw [rank_certificate _ _ _ correct]
  simp only [Certified,CertifiedBefore,Fin.isLt,true_implies,local_yes]

private theorem flatmap_member_length {A B : Type} (f : A → List B) (xs : List A)
    (x : A) (mem : x ∈ xs) : (f x).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => cases mem
  | cons head xs ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.le_add_right _ _
    · exact (ih tail).trans (Nat.le_add_left _ _)

/-- A framed call to a local program uses at most three times the raw
instance length plus one, including the unary program-length prefix. -/
theorem local_frame_length (I : Instance) (i : Fin I.queries) (h : History i) :
    (frame (I.localProgram i) (List.ofFn h)).length ≤ 3*(encodeInstance I).length+1 := by
  have field := flatmap_member_length (fun j => encodeProgram (I.localProgram j)) (List.finRange I.queries)
    i (List.mem_finRange i)
  have iLt := i.isLt
  simp only [encodeProgram,List.length_append,unary_length] at field
  simp only [frame,encodeInstance,ActualRankEncoding.encodeFields,encodeProgram,List.length_append,unary_length,List.length_ofFn]
  omega

private theorem polynomial_monotone (p : Polynomial Nat) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b hab
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add (hp hab) (hq hab)
  | monomial n a =>
    intro x y hxy
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left hxy n)

private theorem read_program_bounds {raw program rest : List Bool} (h : readProgram raw = some (program,rest)) :
    program.length ≤ raw.length ∧ rest.length ≤ raw.length := by
  unfold readProgram at h
  cases prefixRead : readUnary raw with
  | none => simp [prefixRead] at h
  | some pair =>
    obtain ⟨length,tail⟩ := pair
    have lengthRaw := readUnary_length prefixRead
    by_cases fits : length ≤ tail.length
    · simp [prefixRead,fits] at h
      obtain ⟨rfl,rfl⟩ := h
      simp only [List.length_take,List.length_drop]
      omega
    · simp [prefixRead,fits] at h

private theorem read_programs_bounds {n : Nat} {raw rest : List Bool} {program : Fin n → List Bool}
    (h : ActualRankEncoding.readFields (fun _ : Fin n => readProgram) raw = some (program,rest)) :
    ∀ i, (program i).length ≤ raw.length := by
  induction n generalizing raw rest with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    cases first : readProgram raw with
    | none => simp [ActualRankEncoding.readFields,first] at h
    | some pair =>
      obtain ⟨head,tail⟩ := pair
      obtain ⟨headBound,tailBound⟩ := read_program_bounds first
      cases next : ActualRankEncoding.readFields (fun _ : Fin n => readProgram) tail with
      | none => simp [ActualRankEncoding.readFields,first,next] at h
      | some pair =>
        obtain ⟨programs,suffix⟩ := pair
        simp [ActualRankEncoding.readFields,first,next] at h
        obtain ⟨rfl,rfl⟩ := h
        refine Fin.cases headBound (fun i => ?_)
        exact (ih next i).trans tailBound

private theorem read_header_bounds {raw : List Bool} {header : RankHeaderTM.Header}
    (h : RankHeaderTM.readHeader raw = some header) :
    header.queries ≤ raw.length ∧ header.circuits.length ≤ raw.length := by
  unfold RankHeaderTM.readHeader at h
  cases prefixRead : readUnary raw with
  | none => simp [prefixRead] at h
  | some pair =>
    obtain ⟨q,tail⟩ := pair
    have lengthRaw := readUnary_length prefixRead
    by_cases fits : 2*(q*q) ≤ tail.length
    · simp [prefixRead,fits] at h
      subst header
      simp only [List.length_drop]
      omega
    · simp [prefixRead,fits] at h

private theorem read_instance_bounds {raw : List Bool} {I : Instance} (h : readInstance raw = some I) :
    I.queries ≤ raw.length ∧ ∀ i, (I.localProgram i).length ≤ raw.length := by
  unfold readInstance at h
  cases headed : RankHeaderTM.readHeader raw with
  | none => simp [headed] at h
  | some header =>
    obtain ⟨width,rest⟩ := read_header_bounds headed
    cases fields : ActualRankEncoding.readFields (fun _ : Fin header.queries => readProgram) header.circuits with
    | none => simp [headed,fields] at h
    | some pair =>
      obtain ⟨programs,suffix⟩ := pair
      have sizes := read_programs_bounds fields
      cases circ : ActualRankEncoding.readCircuit header.queries suffix with
      | none => simp [headed,fields,circ] at h
      | some pair =>
        obtain ⟨output,threshold⟩ := pair
        simp [headed,fields,circ] at h
        subst I
        exact ⟨width,fun i => (sizes i).trans rest⟩

theorem raw_local_frame_length {raw : List Bool} {I : Instance} (decoded : readInstance raw = some I)
    (i : Fin I.queries) (h : History i) :
    (frame (I.localProgram i) (List.ofFn h)).length ≤ 3*raw.length+1 := by
  obtain ⟨count,fields⟩ := read_instance_bounds decoded
  have bound := fields i
  have index := i.isLt
  simp only [frame,List.length_append,unary_length,List.length_ofFn]
  omega

theorem local_query_length (G : Generator) (I : Instance) (i : Fin I.queries) (h : History i) :
    (localWord G I i h).length ≤ G.queryClock.eval (3*(encodeInstance I).length+1) :=
  (generated_query_length G (I.localProgram i) (List.ofFn h)).trans
    (polynomial_monotone G.queryClock (local_frame_length I i h))

/-- Runtime and query sizing use the actual input word, even when padding
or threshold bits differ from the encoder's canonical choices. -/
theorem raw_local_query_length (G : Generator) {raw : List Bool} {I : Instance}
    (decoded : readInstance raw = some I) (i : Fin I.queries) (h : History i) :
    (localWord G I i h).length ≤ G.queryClock.eval (3*raw.length+1) :=
  (generated_query_length G (I.localProgram i) (List.ofFn h)).trans
    (polynomial_monotone G.queryClock (raw_local_frame_length decoded i h))

/-- The rank threshold bounds the number of histories where the acceptance
certificate can request a SAT witness. -/
theorem certificate_slots (G : Generator) (I : Instance) (accepted : Accepts G I) :
    (I.threshold+1)*I.queries ≤ 2^I.queries*I.queries := by
  have size := rank_bound accepted.1 accepted.2
  exact Nat.mul_le_mul_right I.queries size

end NPOracle.SATQueryCertificate.ProgramRank
