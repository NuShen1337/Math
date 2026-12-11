import Theoretical.Machines.SAT.SATProgramCertifyTranscriptStep

namespace NPOracle.SATProgramCertifyTranscriptTM

open Turing StateTransition SATQueryCertificate

noncomputable section

def transcriptClock (G : Generator) (rawLength : Nat) : Nat :=
  rawLength*coordinateClock G rawLength (ProgramRank.localFieldTime G rawLength)+1

private theorem history_take {n : Nat} (v : Transcript n) (i : Fin n) :
    List.ofFn (NPOracle.history v i) = (List.ofFn v).take i.val := by
  have le : i.val ≤ (List.ofFn v).length := by
    rw [List.length_ofFn]
    exact i.isLt.le
  apply List.ext_getElem
  · simp [List.length_take_of_le le]
  · intro j hj₁ hj₂
    simp [NPOracle.history,List.getElem_take]

private def legalFrom (G : Generator) (I : ProgramRank.Instance) (v : Transcript I.queries) (index : Nat) : Prop :=
  ∀ i : Fin I.queries, index ≤ i.val → v i = true → ProgramRank.system G I i (NPOracle.history v i)

private theorem legal_step (G : Generator) (I : ProgramRank.Instance) (v : Transcript I.queries) (i : Fin I.queries)
    (ok : v i = true → ProgramRank.system G I i (NPOracle.history v i)) :
    legalFrom G I v i.val ↔ legalFrom G I v (i.val+1) := by
  constructor
  · exact fun h j ij yes => h j (by omega) yes
  · intro rest j ij b
    by_cases eq : i.val = j.val
    · have e : i = j := Fin.ext eq
      subst j
      exact ok b
    · exact rest j (by omega) b

private theorem coordinate_correct (G : Generator) (I : ProgramRank.Instance) (v : Transcript I.queries) (i : Fin I.queries) :
    (!v i || ProgramRank.localBit G I i (NPOracle.history v i)) = true ↔
      v i = true → ProgramRank.system G I i (NPOracle.history v i) := by
  cases v i <;> simp [ProgramRank.localBit_correct]

private theorem clock_succ (n cost : Nat) : cost+(n*cost+1) = (n+1)*cost+1 := by ring

private theorem run_remaining (G : Generator) {raw : List Bool} {I : ProgramRank.Instance} {header : RankHeaderTM.Header}
    (parsed : ProgramRank.readInstance raw = some I) (headed : RankHeaderTM.readHeader raw = some header)
    (v : Transcript I.queries) (index count : Nat) (sz : index+count = I.queries) :
    let bits := List.ofFn v
    let C := coordinateClock G raw.length (ProgramRank.localFieldTime G raw.length)
    ∃ c, Runs G (ready G .next header.circuits (bits.take index) (bits.drop index) [] index) c (count*C+1) ∧
      c.l = none ∧ (verdict c.var = some true ↔ legalFrom G I v index) ∧
      (verdict c.var = some true → c = finished G header.circuits bits [] I.queries true) := by
  induction count generalizing index with
  | zero =>
    have e : index = I.queries := by omega
    subst index
    have len : (List.ofFn v).length = I.queries := List.length_ofFn
    have take : (List.ofFn v).take I.queries = List.ofFn v := List.take_of_length_le len.le
    have drop : (List.ofFn v).drop I.queries = [] := List.drop_of_length_le len.le
    simp only [take,drop,Nat.zero_mul,Nat.zero_add]
    refine ⟨finished G header.circuits (List.ofFn v) [] I.queries true,
      one G (choose_done G header.circuits (List.ofFn v) I.queries),rfl,?_,fun _ => rfl⟩
    exact ⟨fun _ i hi => by omega,fun _ => rfl⟩
  | succ count ih =>
    have lt : index < I.queries := by omega
    let i : Fin I.queries := ⟨index,lt⟩
    let h := NPOracle.history v i
    let bits := List.ofFn v
    have guard : index < bits.length := by simpa [bits] using lt
    let C := coordinateClock G raw.length (ProgramRank.localFieldTime G raw.length)
    let ok := !v i || ProgramRank.localBit G I i h
    have drop : bits.drop index = v i :: bits.drop (index+1) := by
      rw [List.drop_eq_getElem_cons guard]
      simp [bits,i]
    have take : bits.take (index+1) = bits.take index ++ [v i] := by
      rw [List.take_succ_eq_append_getElem guard]
      simp [bits,i]
    have localRun := run_coordinate G parsed headed i h (v i) (bits.drop (index+1))
    dsimp only at localRun
    change Runs G (ready G .next header.circuits (List.ofFn h) (v i::bits.drop (index+1)) [] index)
      (if ok then ready G .next header.circuits (List.ofFn h++[v i]) (bits.drop (index+1)) [] (index+1)
        else finished G header.circuits (List.ofFn h) (bits.drop (index+1)) index false) C at localRun
    have hist : List.ofFn h = bits.take index := history_take v i
    rw [hist,← take,← drop] at localRun
    cases b : ok with
    | false =>
      simp only [b,Bool.false_eq_true,ite_false] at localRun
      have no : ¬legalFrom G I v index := by
        intro all
        have yes := (coordinate_correct G I v i).mpr (all i le_rfl)
        change ok = true at yes
        rw [b] at yes
        cases yes
      have spend : C ≤ (count+1)*C+1 := by rw [Nat.add_mul,Nat.one_mul]; omega
      exact ⟨_,weaken G localRun spend,rfl,by simpa [verdict,finished] using no,fun eq => by cases eq⟩
    | true =>
      simp only [b,ite_true] at localRun
      obtain ⟨c,ran,halt,correct,clean⟩ := ih (index+1) (by omega)
      have all := follow G localRun ran
      have advance : legalFrom G I v index ↔ legalFrom G I v (index+1) :=
        legal_step G I v i ((coordinate_correct G I v i).mp b)
      exact ⟨c,(clock_succ count C) ▸ all,halt,correct.trans advance.symm,clean⟩

/-- From one complete transcript on tape, the finite machine checks all
true answer claims against the actual generated SAT queries. On success
the original transcript and program stream are recoverable from the
machine's history and archive tapes. -/
theorem run_transcript (G : Generator) {raw : List Bool} {I : ProgramRank.Instance} {header : RankHeaderTM.Header}
    (parsed : ProgramRank.readInstance raw = some I) (headed : RankHeaderTM.readHeader raw = some header)
    (v : Transcript I.queries) :
    ∃ c : Cfg G, Nonempty (EvalsToInTime (machine G).step (start G header.circuits (List.ofFn v)) (some c)
      (transcriptClock G raw.length)) ∧ c.l = none ∧
      (verdict c.var = some true ↔ Certified (ProgramRank.system G I) v) ∧
      (verdict c.var = some true → c = finished G header.circuits (List.ofFn v) [] I.queries true) := by
  obtain ⟨_,_,fits,_⟩ := SATProgramAllFieldsTM.header_info parsed headed
  obtain ⟨c,ran,halt,correct,clean⟩ := run_remaining G parsed headed v 0 I.queries (Nat.zero_add _)
  simp only [List.take_zero,List.drop_zero] at ran
  have bound := Nat.add_le_add_right (Nat.mul_le_mul_right (coordinateClock G raw.length (ProgramRank.localFieldTime G raw.length)) fits) 1
  exact ⟨c,weaken G ran bound,halt,by simpa [legalFrom,Certified,CertifiedBefore] using correct,clean⟩

end

end NPOracle.SATProgramCertifyTranscriptTM
