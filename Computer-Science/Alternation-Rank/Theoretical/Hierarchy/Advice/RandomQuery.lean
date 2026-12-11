import Theoretical.Hierarchy.Advice.RandomQueryGenerate
import Theoretical.Hierarchy.Advice.RandomQueryOutput
import Theoretical.Machines.BitOracle.BitMachineClean
import Theoretical.Machines.BitOracle.BitOraclePrecomposeTrace
import Theoretical.Machines.BitOracle.BitOracleRepeatModel

namespace NPOracle.RandomQuery

open Turing StateTransition Polynomial SATQueryCertificate RawSATBatch

noncomputable section

variable (G : Generator) (p q : Polynomial Nat)

open BitOracleTime
open BitOracleRepeat (DecidesOn)

theorem size_input (word : List Bool) (tape : Transcript (p.eval word.length)) :
    (beforeInput word tape).length = (inputSize p).eval word.length := by
  simp only [beforeInput,frame,ThresholdEncoding.unary,List.length_append,List.length_replicate,
    List.length_ofFn,List.length_cons,List.length_nil,inputSize,eval_add,eval_mul,eval_C,eval_X]
  omega

theorem query_length (word : List Bool) (tape : Transcript (p.eval word.length)) :
    (G.generate (beforeInput word tape)).length ≤ (bound G p).eval word.length := by
  rw [bound,eval_comp,← size_input p word tape]
  exact BitMachineCompose.output_length (timedGenerator G) _

theorem enough (word : List Bool) (tape : Transcript (p.eval word.length)) :
    q.eval (G.generate (beforeInput word tape)).length ≤ (reserve G p q).eval word.length := by
  rw [reserve,eval_comp]
  exact nat_polynomial_eval_monotone q (query_length G p word tape)

theorem raw (word : List Bool) (tape : Transcript (p.eval word.length))
    (coins rest : List Bool) (used : coins.length = q.eval (G.generate (beforeInput word tape)).length) :
    let data := beforeInput word tape
    let query := G.generate data
    RunsIn G p q (initList (machine G p q) (data ++ (coins ++ rest)))
      (done G p q word.length query.length rest (frame query coins)) ((time G p q).eval word.length) := by
  let n := word.length
  let data := beforeInput word tape
  let query := G.generate data
  have a := input_run G p q word tape (coins ++ rest)
  have b := build_query G p q data (coins ++ rest) n
  have c := output_frame G p q n rest query coins
  rw [used] at c
  refine widen G p q (follow G p q (follow G p q a b) c) ?_
  have size := query_length G p word tape
  have reserveSize := enough G p q word tape
  have schedule := nat_polynomial_eval_monotone (UnaryScheduleTM.timeBound (second q)) size
  simp only [time,eval_add,eval_mul,eval_C,eval_X,eval_comp] at *
  simp only [n,query,data,size_input p word tape] at *
  simp only [inputSize,eval_add,eval_mul,eval_C,eval_X] at *
  omega

/-- The preprocessor returns a clean frame suitable for a new machine.
Only the prescribed prefix of the fresh random tape becomes part of it. -/
theorem clean_frame (word : List Bool) (tape : Transcript (p.eval word.length))
    (coins rest : List Bool) (used : coins.length = q.eval (G.generate (beforeInput word tape)).length) :
    let data := beforeInput word tape
    let bits := data ++ (coins ++ rest)
    Nonempty (TM2OutputsInTime (clean G p q) bits
      (some (frame (G.generate data) coins)) ((clock G p q).eval bits.length)) := by
  let data := beforeInput word tape
  let bits := data ++ (coins ++ rest)
  let A := machine G p q
  let c := done G p q word.length (G.generate data).length rest (frame (G.generate data) coins)
  have le : word.length ≤ bits.length := by
    simp only [bits,data,size_input p word tape,List.length_append,inputSize,eval_add,eval_C,eval_mul,eval_X]; omega
  have run := widen G p q (raw G p q word tape coins rest used) (nat_polynomial_eval_monotone (time G p q) le)
  have h := BitMachineClean.clean_clock A bits c _ run rfl
  have eq : (clock G p q).eval bits.length = (time G p q).eval bits.length +
      (BitMachineClean.workSlots A).length *
        (bits.length + (time G p q).eval bits.length * StackRunSize.machineBound A + 1) + 3 := by
    simp [clock,BitMachineClean.clock,A]
  dsimp only
  rw [eq]
  exact h

def composed (M : Machine) : Machine :=
  BitOraclePrecompose.machine (clean G p q) (Equiv.refl Bool) (Equiv.refl Bool) M

def total (t : Polynomial Nat) :=
  (clock G p q).comp (inputSize p + reserve G p q) + t.comp (bound G p) +
    C 2 * (C 2 * bound G p + C 1 + reserve G p q) + C 4

theorem compose_trace (M : Machine) (O : List Bool → Bool) (t : Polynomial Nat)
    (word : List Bool) (tape : Transcript (p.eval word.length)) (coins rest : List Bool)
    (used : coins.length = q.eval (G.generate (beforeInput word tape)).length)
    (full : (coins ++ rest).length = (reserve G p q).eval word.length) (b : Bool)
    {log : List (List Bool)}
    (back : BitOracleRepeat.Reports M O (frame (G.generate (beforeInput word tape)) coins)
      (t.eval (G.generate (beforeInput word tape)).length) log b) :
    BitOracleRepeat.Reports (composed G p q M) O (beforeInput word tape ++ (coins ++ rest))
      ((total G p q t).eval word.length) log b := by
  let src := beforeInput word tape ++ (coins ++ rest)
  let query := G.generate (beforeInput word tape)
  let mid := frame query coins
  let A := clean G p q
  obtain ⟨c,trace,halt,out⟩ := back
  obtain ⟨firstRun⟩ := clean_frame G p q word tape coins rest used
  have firstOut : TM2OutputsInTime A (src.map (Equiv.refl Bool).symm)
      (some (mid.map (Equiv.refl Bool).symm)) ((clock G p q).eval src.length) := by
    have changeWords (x y : List Bool) (hx : x = src) (hy : y = mid) :
        TM2OutputsInTime A x (some y) ((clock G p q).eval src.length) := by
      subst x y; exact firstRun
    exact changeWords _ _ (List.map_id src) (List.map_id mid)
  have combined := BitOraclePrecompose.precompose_trace (A := A) (B := M) (oracle := O)
    (input := Equiv.refl Bool) (output := Equiv.refl Bool)
    _ mid c halt _ _ log firstOut trace
  refine ⟨BitOraclePrecompose.finished A M c,?_,rfl,?_⟩
  · refine combined.widen ?_
    have size := query_length G p word tape
    have le := nat_polynomial_eval_monotone t size
    have len : src.length = (inputSize p + reserve G p q).eval word.length := by
      rw [eval_add]; exact (List.length_append).trans (congrArg₂ Nat.add (size_input p word tape) full)
    have small : mid.length ≤ 2*(bound G p).eval word.length + 1 + (reserve G p q).eval word.length := by
      simp only [mid,frame,ThresholdEncoding.unary,query,List.length_append,List.length_replicate,
        List.length_cons,List.length_nil] at *
      omega
    rw [len]
    simp only [total,eval_add,eval_mul,eval_C,eval_comp] at *
    omega
  · exact (congrArg (fun s => s.map M.outputAlphabet)
      (BitOraclePrecompose.second_stack (A := A) (B := M) c M.base.k₁)).trans out

end

end NPOracle.RandomQuery
