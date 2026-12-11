import Theoretical.Machines.BitOracle.BitOracleHandoff

namespace NPOracle.BitOracleSequence

open Turing StateTransition BitOracleTime BitMachineCompose
open BitOracleReplace (Segment)
open BitOraclePrecompose (secondImage finished)
open BitQuerySubstitution (Returns)

variable (A B : Machine) (O : List Bool → Bool)

private theorem second_step (a b : B.base.Cfg) (h : B.step O a = some b) :
    (sequence A B).step O (secondImage A.base B a) = some (secondImage A.base B b) := by
  obtain ⟨tag,r,t⟩ := a
  cases tag with
  | none => cases h
  | some l =>
    exact BitOraclePrecompose.second_step (A := A.base) (input := A.inputAlphabet)
      (output := A.outputAlphabet) h

private theorem stop (c : B.base.Cfg) (h : c.l = none) :
    Runs A B O (secondImage A.base B c) (finished A.base B c) 1 := by
  obtain ⟨tag,r,t⟩ := c
  change tag = none at h
  subst tag
  exact Segment.single (BitOraclePrecompose.finish_step (A := A.base) (B := B) (oracle := O)
    (input := A.inputAlphabet) (output := A.outputAlphabet) ⟨none,r,t⟩ rfl)

/-- Both machines may make adaptive calls. Recoding the first machine's
oracle alphabet is local to its instructions. Only the intermediate
word has to be transferred between the two phases. -/
theorem run (sep : Separate A) {data mid out : List Bool} {p q : Nat}
    (first : Clean A O data mid p) (second : Returns B O mid out q) :
    Returns (sequence A B) O data out (p + q + 2 * mid.length + 4) := by
  obtain ⟨c,runB,halt,output⟩ := second
  have entry : image A B (BitOracleReplay.initial A data) =
      BitOracleReplay.initial (sequence A B) data := by
    unfold BitOracleReplay.initial
    rw [idle A B _ (init_else _ _ (Ne.symm sep.1))]
    exact first_start (out := A.outputAlphabet) (inp := B.inputAlphabet) _
  have pre := map_timed_run _ (first_step A B O) first
  rw [entry] at pre
  have midRun := handoff A B O mid sep
  have post := map_timed_run _ (second_step A B O) runB
  have full := Segment.join (Segment.join pre midRun) (Segment.join post (stop A B O c halt))
  refine ⟨finished A.base B c,Segment.extend full (by omega),rfl,?_⟩
  exact (congrArg (fun t => t.map B.outputAlphabet)
    (BitOraclePrecompose.second_stack c B.base.k₁)).trans output

end NPOracle.BitOracleSequence
