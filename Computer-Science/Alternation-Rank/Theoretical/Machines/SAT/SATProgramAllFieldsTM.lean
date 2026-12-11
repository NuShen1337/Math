import Theoretical.Machines.SAT.SATProgramAllFieldsRound
import Theoretical.Machines.SAT.SATProgramAllFieldsResultModel

namespace NPOracle.SATProgramAllFieldsTM

open Turing StateTransition SATQueryCertificate

noncomputable section

private theorem run_no_fields (G : Generator) (raw : List Bool) (n : Nat) :
    Runs G (ready G raw [] [] n 0) (success G raw n) 1 := one G rfl

private theorem clock_cons (count cost : Nat) : cost+(count*cost+1) = (count+1)*cost+1 := by ring

private theorem field_split (G : Generator) (I : ProgramRank.Instance) (i : Fin I.queries)
    (ok : localRespects G I i) :
    (∀ j : Fin I.queries, i.val ≤ j.val → localRespects G I j) ↔
      ∀ j : Fin I.queries, i.val+1 ≤ j.val → localRespects G I j := by
  constructor
  · exact fun all j hj => all j (by omega)
  · intro rest j hj
    by_cases eq : i.val = j.val
    · have e : i = j := Fin.ext eq
      exact e ▸ ok
    · exact rest j (by omega)

private theorem run_remaining (G : Generator) {raw : List Bool} {I : ProgramRank.Instance} {header : RankHeaderTM.Header}
    (parsed : ProgramRank.readInstance raw = some I) (headed : RankHeaderTM.readHeader raw = some header)
    (positive negative : List Bool) (hp : positive.length = I.queries*I.queries)
    (hn : negative.length = I.queries*I.queries) (combine : positive++negative = header.signs)
    (index count : Nat) (length : index+count = I.queries) :
    let n := I.queries
    let bound := allClock G count raw.length (selectedClock G raw.length)
    ∃ c, Runs G (ready G header.circuits (positive.drop (index*n)) (negative.drop (index*n)) index count) c bound ∧
      c.l = none ∧ (readResult c.var = some true ↔ ∀ j : Fin n, index ≤ j.val → localRespects G I j) ∧
      (readResult c.var = some true → c = success G header.circuits n) := by
  classical
  induction count generalizing index with
  | zero =>
    have e : index = I.queries := by omega
    subst index
    have dropP : positive.drop (I.queries*I.queries) = [] := List.drop_of_length_le hp.le
    have dropN : negative.drop (I.queries*I.queries) = [] := List.drop_of_length_le hn.le
    simp only [dropP,dropN,allClock,Nat.zero_mul,Nat.zero_add]
    refine ⟨success G header.circuits I.queries,run_no_fields G _ _,rfl,?_,fun _ => rfl⟩
    exact ⟨fun _ i h => by omega,fun _ => rfl⟩
  | succ count ih =>
    have lt : index < I.queries := by omega
    let i : Fin I.queries := ⟨index,lt⟩
    have left : I.queries-index = count+1 := by omega
    have rest : I.queries-(index+1) = count := by omega
    obtain ⟨proceed,reject⟩ := run_round G parsed headed i positive negative hp hn combine
    change _ → Runs G (ready G header.circuits (positive.drop (index*I.queries)) (negative.drop (index*I.queries))
      index (I.queries-index)) (ready G header.circuits (positive.drop ((index+1)*I.queries))
      (negative.drop ((index+1)*I.queries)) (index+1) (I.queries-(index+1))) _ at proceed
    change _ → ∃ c, Runs G (ready G header.circuits (positive.drop (index*I.queries))
      (negative.drop (index*I.queries)) index (I.queries-index)) c _ ∧ c.l = none ∧ readResult c.var = some false at reject
    rw [left,rest] at proceed
    rw [left] at reject
    let L := raw.length
    let F := selectedClock G L
    by_cases valid : localRespects G I i
    · obtain ⟨c,timed,halt,good,clean⟩ := ih (index+1) (by omega)
      have h := follow G (proceed valid) timed
      have fits : roundClock G L F + allClock G count L F = allClock G (count+1) L F := clock_cons _ _
      exact ⟨c,fits ▸ h,halt,good.trans (field_split G I i valid).symm,clean⟩
    · obtain ⟨c,timed,halt,result⟩ := reject valid
      have fits : roundClock G L F ≤ allClock G (count+1) L F := by
        rw [allClock, Nat.add_mul, Nat.one_mul]
        omega
      exact ⟨c,weaken G timed fits,halt,⟨fun e => by simp [result] at e,fun forallGood => False.elim (valid (forallGood i le_rfl))⟩,
        fun e => by simp [result] at e⟩

/-- A single finite machine traverses all decoded fields in order, reusing
its local solver and stack area. Its terminal bit is exactly the signed
monotonicity of the interpreted SAT system. On success the program field
stream is preserved and the entire field workspace has been cleared. -/
theorem run_all_fields (G : Generator) {raw : List Bool} {I : ProgramRank.Instance} {header : RankHeaderTM.Header}
    (parsed : ProgramRank.readInstance raw = some I) (headed : RankHeaderTM.readHeader raw = some header)
    (positive negative : List Bool) (hp : positive.length = I.queries*I.queries)
    (hn : negative.length = I.queries*I.queries) (combine : positive++negative = header.signs) :
    ∃ c : Cfg G, Nonempty (EvalsToInTime (machine G).step (start G header.circuits positive negative I.queries) (some c)
      (allClock G raw.length raw.length (selectedClock G raw.length))) ∧
      c.l = none ∧ (readResult c.var = some true ↔ Respects I.signs.graph (ProgramRank.system G I)) ∧
      (readResult c.var = some true → c = success G header.circuits I.queries) := by
  obtain ⟨_,_,size,_⟩ := header_info parsed headed
  obtain ⟨c,run,halt,correct,clean⟩ := run_remaining G parsed headed positive negative hp hn combine 0 I.queries (Nat.zero_add _)
  simp only [Nat.zero_mul,List.drop_zero] at run
  have fits : allClock G I.queries raw.length (selectedClock G raw.length) ≤
      allClock G raw.length raw.length (selectedClock G raw.length) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ size) _
  exact ⟨c,weaken G run fits,halt,by simpa [Respects,localRespects] using correct,clean⟩

end

end NPOracle.SATProgramAllFieldsTM
