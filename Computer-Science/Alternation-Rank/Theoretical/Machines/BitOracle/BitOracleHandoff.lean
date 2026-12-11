import Theoretical.Machines.BitOracle.BitOracleRecode
import Theoretical.Machines.BitOracle.BitOracleReplaceBridge

namespace NPOracle.BitOracleSequence

open Turing StateTransition BitOracleTime BitMachineCompose
open BitOracleReplace (Segment)

variable (A B : Machine)

theorem idle (c : A.base.Cfg) (h : c.stk A.queryStack = []) :
    image A B c = BitOraclePrecompose.firstImage A.base B c := by
  let p := firstPhase A.base B.base
  let t := StackPhaseLink.place p (fun _ => []) c.stk
  have left (k : A.base.K) : t (.inl k) = c.stk k :=
    StackPhaseLink.place_here p (fun _ _ => Sum.inl.inj) _ _ k
  have right (j) : t (.inr j) = [] :=
    StackPhaseLink.place_other p _ _ _ (by rintro ⟨_,e⟩; cases e)
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ t
  congr 1
  apply StackPhaseLink.place_agrees (phase A B) (injective A B)
  · intro k
    let agree (pair : Σ j : Slot A.base B.base, A.base.Γ k ≃ Alphabet A.base B.base j) :=
      t pair.1 = (c.stk k).map pair.2
    change agree (port A B k)
    unfold port
    split
    · subst k
      simp only [agree,right,h,List.map_nil]
    · simp only [agree,left,Equiv.coe_refl,List.map_id_fun,id_eq]
  · rintro (k|k) outside
    · by_cases e : k = A.queryStack
      · subst k
        exact (left _).trans h
      · exact False.elim (outside ⟨k,by change slot A B k = _; simp [slot,port,e]⟩)
    · exact right k

variable (O : List Bool → Bool)

abbrev Runs (a b : Cfg A.base B.base) (n : Nat) := Segment ((sequence A B).step O) a b n

private theorem save (src : List (A.base.Γ A.base.k₁)) (scratch : List Bool) :
    Runs A B O (bridge A.base B.base .save src scratch [])
      (bridge A.base B.base .restore [] ((src.map A.outputAlphabet).reverse ++ scratch) [])
      (src.length + 1) := by
  induction src generalizing scratch with
  | nil => exact Segment.single (save_last (out := A.outputAlphabet) (inp := B.inputAlphabet) scratch)
  | cons b src ih =>
    have step : Runs A B O (bridge A.base B.base .save (b::src) scratch [])
        (bridge A.base B.base .save src (A.outputAlphabet b :: scratch) []) 1 :=
      Segment.single (save_step (out := A.outputAlphabet) (inp := B.inputAlphabet) b src scratch)
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm 1 (src.length + 1)] using Segment.join step (ih (A.outputAlphabet b :: scratch))

private theorem restore (src : List Bool) (dst : List (B.base.Γ B.base.k₀)) :
    Runs A B O (bridge A.base B.base .restore [] src dst)
      (BitOraclePrecompose.secondImage A.base B
        (initList B.base (src.reverse.map B.inputAlphabet.symm ++ dst))) (src.length + 1) := by
  induction src generalizing dst with
  | nil => exact Segment.single (restore_last (out := A.outputAlphabet) (inp := B.inputAlphabet) dst)
  | cons b src ih =>
    have step : Runs A B O (bridge A.base B.base .restore [] (b::src) dst)
        (bridge A.base B.base .restore [] src (B.inputAlphabet.symm b :: dst)) 1 :=
      Segment.single (restore_step (out := A.outputAlphabet) (inp := B.inputAlphabet) b src dst)
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.singleton_append,List.length_cons,Nat.add_comm 1 (src.length + 1)] using
      Segment.join step (ih (B.inputAlphabet.symm b :: dst))

theorem handoff (word : List Bool) (sep : Separate A) :
    Runs A B O (image A B (haltList A.base (word.map A.outputAlphabet.symm)))
      (BitOraclePrecompose.secondImage A.base B (BitOracleReplay.initial B word)) (2*word.length+3) := by
  rw [idle A B _ (halt_else _ _ (Ne.symm sep.2))]
  have start : Runs A B O
      (BitOraclePrecompose.firstImage A.base B (haltList A.base (word.map A.outputAlphabet.symm)))
      (bridge A.base B.base .save (word.map A.outputAlphabet.symm) [] []) 1 :=
    Segment.single (bridge_start (out := A.outputAlphabet) (inp := B.inputAlphabet) _)
  have a := save A B O (word.map A.outputAlphabet.symm) []
  have b := restore A B O word.reverse []
  have eq : (word.map A.outputAlphabet.symm).map A.outputAlphabet = word := by
    simp [List.map_map,Function.comp_def]
  simp only [eq,List.append_nil,List.length_map] at a
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at b
  exact Segment.extend (Segment.join start (Segment.join a b)) (by omega)

end NPOracle.BitOracleSequence
