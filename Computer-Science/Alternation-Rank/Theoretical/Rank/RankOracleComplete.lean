import Theoretical.Rank.ActualRankValueQueryTM
import Theoretical.Machines.BitOracle.BitValueOraclePrecompose
import Theoretical.Machines.BitOracle.BitOracleReplaceTime

namespace NPOracle.BitOracleTime

open Turing StateTransition Polynomial

private noncomputable def rankCompilerClock : Polynomial Nat := C 80 * (X+C 1)^3

private noncomputable def rankQueryClock : Polynomial Nat :=
  (C 2*(X+C 1)+C 1) + C 1 + rankCompilerClock + C 1 + (C 2*(X+X)+C 3) + C 1 +
    (C ActualRankValueQueryTM.garbage.length * (X+rankCompilerClock*C (StackRunSize.machineBound RankInstanceTM.machine)+C 2)+C 1) + C 1

private theorem rankQueryClock_eval (n : Nat) : rankQueryClock.eval n = ActualRankValueQueryTM.clock n := by
  simp only [rankQueryClock,rankCompilerClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_pow,ActualRankValueQueryTM.clock,ActualRankValueQueryTM.clockAt,
    ActualRankValueQueryTM.compileClock,RawNatCompareTM.timeBound]

private theorem final_halt (b : Bool) :
    ActualRankValueQueryTM.final b = haltList ActualRankValueQueryTM.machine.toFinTM2
      [ActualRankValueQueryTM.machine.outputAlphabet.symm b] := by
  refine congrArg (TM2.Cfg.mk (none : Option ActualRankValueQueryTM.Label)
    ({} : ActualRankValueQueryTM.Register)) ?_
  have empty (k : ActualRankValueQueryTM.Stack) (h : k ≠ .answer) :
      (haltList ActualRankValueQueryTM.machine.toFinTM2 [b]).stk k = [] :=
    BitMachineCompose.halt_else ActualRankValueQueryTM.machine.toFinTM2 [b] (k := k) h
  funext k
  cases k with
  | answer => exact (BitMachineCompose.halt_at ActualRankValueQueryTM.machine.toFinTM2 [b]).symm
  | archive => exact (empty .archive (by intro h; cases h)).symm
  | archiveScratch => exact (empty .archiveScratch (by intro h; cases h)).symm
  | work j => exact (empty (.work j) (by intro h; cases h)).symm
  | reply => exact (empty .reply (by intro h; cases h)).symm
  | low side => exact (empty (.low side) (by intro h; cases h)).symm

theorem actual_rank_query_computes (language : List Bool → Prop) (inClass : NondeterministicTime.NEXP₂ language) :
    ∃ (Q : BitValueOracleTime.Machine) (time : Polynomial Nat),
      BitOracleReplace.QueryComputes Q actualRankBits language time := by
  let B := ActualRankValueQueryTM.machine
  obtain ⟨reduce,⟨A⟩,answer⟩ := ActualRankValueQueryTM.decide_nexp_query language inClass
  let size := BitMachineCompose.sizeBound A
  let time := A.time + rankQueryClock.comp size + C 2*(size+C 1) + C 2
  refine ⟨BitValueOraclePrecompose.machine A.tm A.inputAlphabet A.outputAlphabet B,time,fun raw => ?_⟩
  have b := answer raw
  rw [final_halt] at b
  have input : (reduce raw).map B.inputAlphabet.symm = reduce raw := by
    change (reduce raw).map id = reduce raw
    exact List.map_id _
  have stage : Nonempty (EvalsToInTime (B.step actualRankBits)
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
    unfold ActualRankValueQueryTM.clock ActualRankValueQueryTM.clockAt ActualRankValueQueryTM.compileClock RawNatCompareTM.timeBound
    gcongr
  simp only [time,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left clock _)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right len _))) _

/-- Exact actual rank is complete for polynomial-time Turing reductions
with an NEXP₂ oracle, on the original raw bit encoding. -/
theorem actual_rank_fp_nexp_complete : BitValueOracleTime.FPWithNEXP₂Complete actualRankBits := by
  refine ⟨actual_exact_polytime, fun f hf => ?_⟩
  obtain ⟨language,member,M,p,original⟩ := hf
  obtain ⟨Q,q,query⟩ := actual_rank_query_computes language member
  exact BitOracleReplace.replace query original

end NPOracle.BitOracleTime
