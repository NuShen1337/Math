import Theoretical.Rank.RankUniversalModel
import Theoretical.Witness.WitnessFromNP

namespace NPOracle.NondeterministicTime.Diagonal

open Turing ThresholdEncoding GridTiling GridTiling.TapeMachine.BinaryClock
open BitEmit SATQueryCertificate TodaExistential.Timed.CountAccess
open ClockedTM2Budget.Input StackMicrostep

private theorem side :
    Computes (fun x => (counterSideWord x).getD []) := by
  let G : Generator := {
    machine := SideTM.machine
    inputBool := rfl
    outputBool := rfl
    generate := fun x => (counterSideWord x).getD []
    clock := 16 * (Polynomial.X + 1)^2
    runs := by
      intro x
      obtain ⟨w,hw,_,_,run⟩ := SideTM.run_counter_side x
      rw [hw]
      simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
        Polynomial.eval_pow,Polynomial.eval_ofNat,Option.getD_some]
      exact run }
  exact ⟨G,rfl⟩

private theorem zeros {A : Type} {s : A → List Bool} {n : A → Nat}
    (hn : Counts s n) : Writes s (fun a => List.replicate (n a) false) := by
  refine (Writes.loop hn (f := fun _ _ => [false]) (Writes.fixed _ [false])).eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ j ih => simp [List.range_succ,ih,List.replicate_succ']

theorem uniform : PolyReduces Universal TilingLanguage := by
  have input := Writes.input (id : List Bool → List Bool)
  obtain ⟨hi,ht⟩ := read input
  have head := ht.take hi
  have depth := (ht.drop hi).ones
  have len := input.length
  have pad := zeros ((Counts.constant _ 4).mul
    (((len.add len).add depth).add (Counts.constant _ 10)))
  have data := ((len.unary.append len.unary).append input).append pad
  have result : Writes id universalWord := head.append (data.map side)
  obtain ⟨G,hG⟩ := result
  exact ⟨G.generate,⟨RawSATBatch.timedGenerator G⟩,fun x => by
    rw [show G.generate x = universalWord x from hG x]; rfl⟩

theorem encode (r : List Bool) (d : Nat) (suffix : List Bool) :
    let x := frame r (unary d ++ suffix)
    universalWord x = r ++ (counterSideWord (paddedFrame d x.length x)).getD [] := by
  intro x
  have i : index x = r.length := by unfold x frame; rw [List.append_assoc,index_eq]
  have t : argument x = r ++ (unary d ++ suffix) := by
    unfold x frame; rw [List.append_assoc,argument_eq]
  simp only [universalWord,i,t,List.take_left,List.drop_append_length,index_eq]

/-- Each finite clocked program has self-inputs of arbitrarily large
length. The same reduction and the same exponent work for all programs. -/
theorem universal (M : Machine) (N : Nat) :
    ∃ x : List Bool, N ≤ x.length ∧ (Universal x ↔ M.acceptsWithin x (2^x.length)) := by
  let _ := M.base.kFin
  let _ := M.base.ΛFin
  let _ := M.base.σFin
  let _ := M.workAlphabets
  let _ := M.choiceFinite
  let g := M.instructions
  let k := M.base.k₀
  let a := M.inputAlphabet.symm
  let l := M.base.main
  let v := M.base.initialState
  let d := instructionClock (instructions g k a l)
  let r := CounterInputTM.header (tilingHeader g k a l v M.accept)
  let s := List.replicate N false
  let x := frame r (unary d ++ s)
  refine ⟨x,?_,?_⟩
  · simp only [x,frame,s,List.length_append,List.length_replicate]
    omega
  have start : M.start x = baseStart k a l v x := by
    unfold Machine.start baseStart initList
    congr 1
    funext j
    by_cases h : j = M.base.k₀
    · subst j; simp [k,a]
    · simp only [k,dite_eq_right h,Function.update_of_ne h]
  have e : universalWord x = tilingWord g k a l v M.accept x.length x := encode r d s
  unfold Universal Machine.acceptsWithin
  rw [e,start]
  exact tiling_word_acceptance g k a l v M.accept x.length x

end NPOracle.NondeterministicTime.Diagonal
