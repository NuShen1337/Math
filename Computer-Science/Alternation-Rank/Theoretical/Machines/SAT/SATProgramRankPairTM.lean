import Theoretical.Machines.SAT.SATProgramHistoryPairTM
import Theoretical.Machines.SAT.SATProgramRankFieldTM

namespace NPOracle.SATQueryCertificate.ProgramRank

open Turing StateTransition ThresholdEncoding

noncomputable section

/-- The two physical local calls use this common bound, measured in the
length of the unparsed rank input. -/
def localFieldTime (G : Generator) (n : Nat) : Nat :=
  5*n+6+2^(SATGeneratedDecisionTM.exponent G).eval (3*n+1)

def historyPairTime (G : Generator) (n : Nat) : Nat :=
  SATProgramHistoryPairTM.pairTime G n n (localFieldTime G n) (localFieldTime G n)

private theorem header_lengths {raw : List Bool} {header : RankHeaderTM.Header}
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

private theorem left_bits {n : Nat} (S : CertificateVerifier.Signs n) (i : Fin n) (p q : History i) :
    SATProgramHistoryPairTM.historyBits false (SignedHistoryCompareTM.historyRows S i p q) = List.ofFn p := by
  simp [SATProgramHistoryPairTM.historyBits,SATProgramHistoryPairTM.historyLane,
    SignedHistoryCompareTM.historyRows,SignedHistoryCompareTM.plate,List.ofFn_eq_map,Function.comp_def]

private theorem right_bits {n : Nat} (S : CertificateVerifier.Signs n) (i : Fin n) (p q : History i) :
    SATProgramHistoryPairTM.historyBits true (SignedHistoryCompareTM.historyRows S i p q) = List.ofFn q := by
  simp [SATProgramHistoryPairTM.historyBits,SATProgramHistoryPairTM.historyLane,
    SignedHistoryCompareTM.historyRows,SignedHistoryCompareTM.plate,List.ofFn_eq_map,Function.comp_def]

def historyPairBit (G : Generator) (I : Instance) (i : Fin I.queries) (p q : History i) : Bool :=
  CertificateVerifier.implies (CertificateVerifier.localTest I.signs i p q)
    (CertificateVerifier.implies (localBit G I i p) (localBit G I i q))

/-- For a decoded raw rank input, the two local executions use the same
archived field stream and unary index. The machine checks the required
signed implication, returns its exact Boolean value, and restores the
work stacks for another pair. -/
theorem run_rank_history_pair (G : Generator) {raw : List Bool} {I : Instance}
    (parsed : readInstance raw = some I) (i : Fin I.queries) (p q : History i) :
    ∃ header, RankHeaderTM.readHeader raw = some header ∧
      let rows := SignedHistoryCompareTM.historyRows I.signs i p q
      Nonempty (EvalsToInTime (SATProgramHistoryPairTM.machine G).step
        (SATProgramHistoryPairTM.start G header.circuits i.val rows)
        (some (SATProgramHistoryPairTM.final G header.circuits i.val rows (historyPairBit G I i p q)))
        (historyPairTime G raw.length)) := by
  obtain ⟨header,_,headed,qcount,_⟩ := selected_raw_program parsed i
  obtain ⟨h1,_,d1,c1,r1,l1,_,b1⟩ := run_local_field G parsed i p
  obtain ⟨h2,_,d2,c2,r2,l2,_,b2⟩ := run_local_field G parsed i q
  have eq1 := Option.some.inj (d1.symm.trans headed)
  have eq2 := Option.some.inj (d2.symm.trans headed)
  subst h1
  subst h2
  let n := raw.length
  let L := localFieldTime G n
  let rows := SignedHistoryCompareTM.historyRows I.signs i p q
  obtain ⟨hWidth,hWords⟩ := header_lengths headed
  have w : i.val ≤ n := i.isLt.le.trans (qcount ▸ hWidth)
  have width (h : History i) : (List.ofFn h).length ≤ n := by simpa using w
  have pRun := SATProgramHistoryCallTM.run_call_at G header.circuits (List.ofFn p) i.val n L
    hWords (width p) w c1 l1 (some (localBit G I i p)) b1 r1
  have qRun := SATProgramHistoryCallTM.run_call_at G header.circuits (List.ofFn q) i.val n L
    hWords (width q) w c2 l2 (some (localBit G I i q)) b2 r2
  have left := left_bits I.signs i p q
  have right := right_bits I.signs i p q
  change SATProgramHistoryPairTM.historyBits false rows = _ at left
  change SATProgramHistoryPairTM.historyBits true rows = _ at right
  rw [← left] at pRun
  rw [← right] at qRun
  have double := SATProgramHistoryPairTM.run_pair_at G header.circuits i.val n L L rows
    (localBit G I i p) (localBit G I i q) pRun qRun
  have verdict : SATProgramHistoryPairTM.pairBit (SignedHistoryCompareTM.final rows).var.okay
      (localBit G I i p) (localBit G I i q) = historyPairBit G I i p q := by
    unfold rows
    rw [SignedHistoryCompareTM.history_rows_signs]
    simp [SATProgramHistoryPairTM.pairBit,historyPairBit,CertificateVerifier.implies,Bool.or_assoc]
  have casesCount : rows.length = i.val := by simp [rows,SignedHistoryCompareTM.historyRows]
  dsimp only at double
  rw [verdict,casesCount] at double
  obtain ⟨run⟩ := double
  have bound : SATProgramHistoryPairTM.pairTime G i.val n L L ≤ historyPairTime G n := by
    change SATProgramHistoryPairTM.pairTime G i.val n L L ≤ SATProgramHistoryPairTM.pairTime G n n L L
    unfold SATProgramHistoryPairTM.pairTime
    omega
  exact ⟨header,headed,⟨⟨run.toEvalsTo,run.steps_le_m.trans bound⟩⟩⟩

end

end NPOracle.SATQueryCertificate.ProgramRank
