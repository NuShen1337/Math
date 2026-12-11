import Theoretical.Machines.SAT.SATProgramCertifyRowsRound
import Theoretical.Machines.SAT.SATProgramWitnessModel
import Theoretical.Rank.RankRowsTM

namespace NPOracle.SATProgramCertifyRowsTM

open Turing StateTransition SATQueryCertificate

noncomputable section

def chainClock (G : Generator) (L : Nat) := 2^L*roundClock G L+1

private theorem clock_succ (n cost : Nat) : cost+(n*cost+1) = (n+1)*cost+1 := by ring

private theorem run_packed (G : Generator) {raw : List Bool} {I : ProgramRank.Instance} {header : RankHeaderTM.Header}
    (parsed : ProgramRank.readInstance raw = some I) (headed : RankHeaderTM.readHeader raw = some header)
    (width : 0 < I.queries) (words : List (Transcript I.queries)) :
    ∃ c : Cfg G, Runs G (start G header.circuits (words.flatMap List.ofFn) I.queries) c (words.length*roundClock G raw.length+1) ∧
      c.l = none ∧ (verdict c.var = some true ↔ ∀ v ∈ words, Certified (ProgramRank.system G I) v) := by
  classical
  induction words with
  | nil =>
    simp only [List.flatMap_nil,List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact ⟨_,one G (choose_empty G header.circuits I.queries),rfl,by simp [verdict,done]⟩
  | cons v words ih =>
    obtain ⟨passes,rejects⟩ := run_round G parsed headed v (words.flatMap List.ofFn) width
    by_cases legal : Certified (ProgramRank.system G I) v
    · obtain ⟨c,ran,halt,correct⟩ := ih
      have whole := follow G (passes legal) ran
      refine ⟨c,?_,halt,?_⟩
      · simpa only [List.flatMap_cons,List.length_cons,clock_succ] using whole
      · simpa only [List.mem_cons,forall_eq_or_imp,legal,true_and] using correct
    · obtain ⟨c,ran,halt,bad⟩ := rejects legal
      have clock : roundClock G raw.length ≤ (v::words).length*roundClock G raw.length+1 := by
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega
      exact ⟨c,weaken G ran clock,halt,by simp [bad,legal]⟩

/-- Check every row of a packed witness whose size has passed the existing
shape guard. One finite machine performs the complete row scan, sharing
the raw program archive and work area. -/
theorem run_certify_rows (G : Generator) {raw : List Bool} {I : ProgramRank.Instance} {header : RankHeaderTM.Header}
    (parsed : ProgramRank.readInstance raw = some I) (headed : RankHeaderTM.readHeader raw = some header)
    (witness : List Bool) (threshold : I.threshold < 2^I.queries) (length : witness.length = (I.threshold+1)*I.queries) :
    ∃ c : Cfg G, Nonempty (EvalsToInTime (machine G).step (start G header.circuits witness I.queries) (some c)
      (chainClock G raw.length)) ∧ c.l = none ∧ (verdict c.var = some true ↔ ProgramRank.certifyRows G I witness) := by
  by_cases zero : I.queries = 0
  · have all : ProgramRank.certifyRows G I witness := by
      intro a i hi yes
      have := i.isLt
      omega
    rw [zero]
    refine ⟨_,weaken G (one G (choose_zero G header.circuits witness)) (by unfold chainClock; omega),rfl,?_⟩
    simpa [verdict,done] using all
  · have width := Nat.pos_of_ne_zero zero
    let v : Fin (I.threshold+1) → Transcript I.queries := ThresholdEncoding.readTable witness
    let words := List.ofFn v
    have hbits : words.flatMap List.ofFn = witness :=
      (RankRowsTM.encodeWords_ofFn v).trans (RankRowsTM.reencode_rows witness length)
    obtain ⟨c,ran,halt,actual⟩ := run_packed G parsed headed width words
    rw [hbits] at ran
    obtain ⟨_,_,w,_⟩ := SATProgramAllFieldsTM.header_info parsed headed
    have count : words.length ≤ 2^raw.length := by
      rw [show words.length = I.threshold+1 from List.length_ofFn]
      exact threshold.trans_le (Nat.pow_le_pow_right (by decide) w)
    have fits : words.length*roundClock G raw.length+1 ≤ chainClock G raw.length :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ count) 1
    refine ⟨c,weaken G ran fits,halt,actual.trans ⟨?_,?_⟩⟩
    · intro all a
      exact all (v a) (List.mem_ofFn.mpr ⟨a,rfl⟩)
    · intro all t mem
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp mem
      exact all a

end

end NPOracle.SATProgramCertifyRowsTM
