import Theoretical.Hierarchy.Advice.AdaptiveBitError
import Theoretical.Machines.BitOracle.BitOracleSequence

namespace NPOracle.AdaptiveBit

open Turing StateTransition BitOracleTime BitOracleReplay BitQuerySubstitution PrefixSearch
  SATQueryCertificate RawSATBatch Polynomial BitOracleSequence

noncomputable def ordinary (G : Generator) : Machine :=
  let A := timedGenerator G
  { base := A.tm, inputAlphabet := A.inputAlphabet, outputAlphabet := A.outputAlphabet,
    queryStack := A.tm.k₀, queryAlphabet := A.inputAlphabet,
    calls := fun _ => false, resume := fun _ _ => .halt }

theorem ordinary_run (G : Generator) (O : List Bool → Bool) (u : List Bool) :
    Returns (ordinary G) O u (G.generate u) (G.clock.eval u.length) := by
  let A := timedGenerator G
  let bits := (G.generate u).map A.outputAlphabet.symm
  have eq : (ordinary G).step O = A.tm.step := by
    funext c
    obtain ⟨l,v,w⟩ := c
    cases l <;> rfl
  refine ⟨haltList A.tm bits,?_,rfl,?_⟩
  · rw [eq]
    exact ⟨A.outputsFun u⟩
  · change ((haltList A.tm bits).stk A.tm.k₁).map A.outputAlphabet = _
    rw [BitMachineCompose.halt_at]
    simp [bits,List.map_map,Function.comp_def]

variable (P : Tester) (R : PrefixSearch.Task) (H : Generator)

private noncomputable def outputSize := Loop.reqSize R + 1 + Loop.reqSize R

private theorem size (w : List Bool) (t : Transcript (P.coins.eval (R.size w))) :
    (Loop.output P R w t).length = (outputSize R).eval w.length := by
  have len : (Loop.candidate P R w t).length = R.width w := (R.tree_size w _).1
  have eq : (frame w (Loop.candidate P R w t)).length = R.size w := by
    simp only [frame,List.length_append,ThresholdEncoding.unary_length,len,PrefixSearch.Task.size]
  rw [Loop.output_eq,frame,List.append_nil,List.length_append,ThresholdEncoding.unary_length,eq]
  simp only [outputSize,eval_add,eval_one,Loop.req_eval]

theorem timed (hp : P.Runs) :
    ∃ (A : Machine) (time : Polynomial Nat), ∀ w (t : Transcript (P.coins.eval (R.size w))),
      Returns A answerBit (beforeInput w t) (H.generate (Loop.output P R w t)) (time.eval w.length) := by
  obtain ⟨g,hg⟩ := Loop.prepare_writer P R
  let M := Loop.joined g (Loop.machine P.machine)
  let T := Loop.combined P R g + H.clock.comp (outputSize R) + 2 * outputSize R + 4
  refine ⟨sequence M (ordinary H),T,fun w t => ?_⟩
  let a : Loop.Inputs P R := ⟨w,t⟩
  have first := Loop.join g (Loop.machine P.machine) (Loop.original P R a) (Loop.formatted P R a)
    (Loop.output P R w t) (Loop.time P R w) (hg a) (Loop.run P R w t hp)
  rw [← Loop.combined_eq P R g a] at first
  have sep : Separate M := ⟨(fun h => by cases h),(fun h => by cases h)⟩
  have joined := BitOracleSequence.run M (ordinary H) answerBit sep first
    (ordinary_run H answerBit (Loop.output P R w t))
  rw [size] at joined
  simp only [T,eval_add,eval_comp,eval_mul,eval_ofNat]
  exact joined

/-- Every clocked deterministic computation relative to a bounded-error
SAT language is itself a bounded-error SAT computation. The simulator
cannot run beyond the prescribed tick count on a faulty tape. -/
theorem closed {K L : List Bool → Prop} (hk : BPPWithSAT K) (M : Machine) (time : Polynomial Nat)
    (hm : ComputesIn M K time (fun w => [characteristic L w])) : BPPWithSAT L := by
  obtain ⟨⟨G,hG⟩,⟨J,hJ⟩⟩ := writers M
  let Q := fun q => K (G.generate q)
  let R : PrefixSearch.Task := ⟨time,fun w s => report M (state M w s)⟩
  obtain ⟨A,ha,acc⟩ := obtain_tester Q (preimage hk G)
  obtain ⟨B,c,hB⟩ := timed A R J ha
  refine ⟨B,A.randomBits R,c,fun w => ?_⟩
  rw [Loop.coin_eval]
  refine ⟨fun t => report M (state M w (Loop.candidate A R w t)),fun t => ?_,?_⟩
  · have h := hB w t
    rw [Loop.output_eq,hJ] at h
    exact h
  · obtain ⟨d,ran,halt,out⟩ := hm w
    obtain ⟨_,n,le,log⟩ := TraceWithin.of_run M.queryAt ran
    have hf (k s) : characteristic Q (PrefixSearch.Task.request w k s) =
        characteristic K (query M (state M w s)) := by
      change characteristic K (G.generate _) = _
      rw [hG]
    have endEq : state M w ((R.tree w).eval (characteristic Q)) = d :=
      exact_trace M _ _ w hf log halt (R.width w) [] (Nat.le_succ_of_le le) rfl
    refine (Nat.mul_le_mul_left _ (eventCount_mono ?_)).trans (error A Q acc R w)
    intro t wrong same
    apply wrong
    change report M (state M w (Loop.candidate A R w t)) = _
    rw [← same,endEq]
    simp [report,out]

end NPOracle.AdaptiveBit
