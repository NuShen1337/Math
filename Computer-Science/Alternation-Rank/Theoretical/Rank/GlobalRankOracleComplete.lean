import Theoretical.Rank.GlobalRankValueQueryTM
import Theoretical.Machines.BitOracle.BitValueOraclePrecompose
import Theoretical.Machines.BitOracle.BitOracleReplaceTime

namespace NPOracle.BitOracleTime

open Turing StateTransition Polynomial ThresholdEncoding

private noncomputable def expandClock : Polynomial Nat := C 32*(X+C 1)^2

private noncomputable def expandedWidth : Polynomial Nat := C 5*X

private noncomputable def compileExpandedClock : Polynomial Nat := C 80*(expandedWidth+C 1)^3

private noncomputable def clearWidth : Polynomial Nat := expandedWidth +
  expandClock*C (StackRunSize.machineBound GlobalRankExpandTM.machine) +
  compileExpandedClock*C (StackRunSize.machineBound RankInstanceTM.machine)

private noncomputable def rankQueryClock : Polynomial Nat :=
  C 1 + expandClock + C 1 + compileExpandedClock + C 1 +
  (C 2*(expandedWidth+X)+C 3) + C 1 +
  (C GlobalRankValueQueryTM.garbage.length * (clearWidth+C 2)+C 1) + C 1

private theorem rankQueryClock_eval (n : Nat) : rankQueryClock.eval n = GlobalRankValueQueryTM.clock n := by
  simp only [rankQueryClock,clearWidth,compileExpandedClock,expandClock,expandedWidth,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow,
    GlobalRankValueQueryTM.clock,GlobalRankValueQueryTM.clockAt,GlobalRankValueQueryTM.freshBound,
    GlobalRankValueQueryTM.lengthBound,GlobalRankEncoding.lengthBound,GlobalRankExpandTM.timeBound,
    ActualRankValueQueryTM.compileClock,RawNatCompareTM.timeBound]

theorem global_rank_query_computes (language : List Bool → Prop) (inClass : NondeterministicTime.NEXP₂ language) :
    ∃ (Q : BitValueOracleTime.Machine) (time : Polynomial Nat),
      BitOracleReplace.QueryComputes Q globalRankBits language time := by
  let B := GlobalRankValueQueryTM.machine
  obtain ⟨reduce,⟨A⟩,answer⟩ := global_rank_one_value_call language inClass
  let size := BitMachineCompose.sizeBound A
  let time := A.time + rankQueryClock.comp size + C 2*(size+C 1) + C 2
  refine ⟨BitValueOraclePrecompose.machine A.tm A.inputAlphabet A.outputAlphabet B,time,fun raw => ?_⟩
  obtain ⟨I,reads,truth⟩ := answer raw
  have bit : decide (I.threshold ≤ readNat (globalRankBits (reduce raw))) = characteristic language raw := by
    unfold characteristic
    by_cases h : language raw
    · simp [h,truth.mp h]
    · have no : ¬I.threshold ≤ readNat (globalRankBits (reduce raw)) := fun t => h (truth.mpr t)
      simp [h,no]
  have b := GlobalRankValueQueryTM.run_rank_value_query reads
  rw [bit] at b
  have input : (reduce raw).map B.inputAlphabet.symm = reduce raw := by
    change (reduce raw).map id = reduce raw
    exact List.map_id _
  have stage : Nonempty (EvalsToInTime (B.step globalRankBits)
      (initList B.toFinTM2 ((reduce raw).map B.inputAlphabet.symm))
      (some (haltList B.toFinTM2 [B.outputAlphabet.symm (characteristic language raw)]))
      (rankQueryClock.eval (reduce raw).length)) := by
    rw [rankQueryClock_eval,input]
    exact b
  obtain ⟨run⟩ := BitValueOraclePrecompose.run_precompose (ins := A.inputAlphabet)
    (out := A.outputAlphabet) (raw.map A.inputAlphabet.symm) (reduce raw)
    [B.outputAlphabet.symm (characteristic language raw)] (A.outputsFun raw) stage
  refine ⟨⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩⟩
  have len : (reduce raw).length ≤ size.eval raw.length := BitMachineCompose.output_length A raw
  have clock : rankQueryClock.eval (reduce raw).length ≤ rankQueryClock.eval (size.eval raw.length) := by
    rw [rankQueryClock_eval,rankQueryClock_eval]
    unfold GlobalRankValueQueryTM.clock GlobalRankValueQueryTM.clockAt GlobalRankValueQueryTM.freshBound
      GlobalRankValueQueryTM.lengthBound GlobalRankEncoding.lengthBound GlobalRankExpandTM.timeBound
      ActualRankValueQueryTM.compileClock RawNatCompareTM.timeBound
    gcongr
  simp only [time,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left clock _)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right len _))) _

/-- Exact structural rank is complete for polynomial-time Turing
reductions with an NEXP₂ oracle. -/
theorem global_rank_fp_nexp_complete : BitValueOracleTime.FPWithNEXP₂Complete globalRankBits := by
  refine ⟨global_exact_polytime, fun f hf => ?_⟩
  obtain ⟨language,member,M,p,original⟩ := hf
  obtain ⟨Q,q,query⟩ := global_rank_query_computes language member
  exact BitOracleReplace.replace query original

end NPOracle.BitOracleTime
