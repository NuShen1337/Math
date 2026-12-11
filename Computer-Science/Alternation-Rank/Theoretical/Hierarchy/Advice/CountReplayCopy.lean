import Theoretical.Hierarchy.Advice.CountReplayStep

namespace NPOracle.CountReplay

open Turing
open BitOracleReplace (Segment)

attribute [local instance] FinTM2.kDecidableEq

variable (M : BitValueOracleTime.Machine) (O : List Bool → Bool)
  (l : M.Λ) (v : M.σ) (t : Work M)

private theorem take_all (xs : List (M.Γ M.queryStack)) (acc : List Bool) :
    Runs M O (stage M (.take l) v (Function.update t M.queryStack xs) acc [])
      (stage M (.restore l) v (Function.update t M.queryStack [])
        ((xs.map M.queryAlphabet).reverse ++ acc) []) (xs.length+1) := by
  induction xs generalizing acc with
  | nil =>
    apply Segment.single
    erw [command M O _ _ _ _ _ rfl]
    simp only [instructions,TM2.stepAux,go]
    erw [work]
    simp [bank,Function.update_idem,stage]
    rfl
  | cons x xs ih =>
    have step : (machine M).step O
        (stage M (.take l) v (Function.update t M.queryStack (x::xs)) acc []) =
        some (stage M (.take l) v (Function.update t M.queryStack xs) (M.queryAlphabet x::acc) []) := by
      erw [command M O _ _ _ _ _ rfl]
      simp only [instructions,TM2.stepAux,go]
      erw [work]
      simp [bank,Function.update_idem,buffer,stage]
      rfl
    simpa [Nat.add_comm 1] using! Segment.join (Segment.single step) (ih (M.queryAlphabet x::acc))

private theorem restore_all (xs dst : List Bool) :
    Runs M O (stage M (.restore l) v (Function.update t M.queryStack
        (dst.map M.queryAlphabet.symm)) xs dst)
      (stage M (.erase l) v (Function.update t M.queryStack
        ((xs.reverse ++ dst).map M.queryAlphabet.symm)) [] (xs.reverse ++ dst)) (xs.length+1) := by
  induction xs generalizing dst with
  | nil =>
    apply Segment.single
    erw [command M O _ _ _ _ _ rfl]
    simp [instructions,TM2.stepAux,go,bank,buffer,stage]
    rfl
  | cons x xs ih =>
    have step : (machine M).step O (stage M (.restore l) v (Function.update t M.queryStack
        (dst.map M.queryAlphabet.symm)) (x::xs) dst) =
        some (stage M (.restore l) v (Function.update t M.queryStack
          ((x::dst).map M.queryAlphabet.symm)) xs (x::dst)) := by
      erw [command M O _ _ _ _ _ rfl]
      simp only [instructions,TM2.stepAux,go,buffer]
      erw [work]
      simp [bank,Function.update_idem,packet,stage]
      rfl
    simpa [Nat.add_comm 1] using! Segment.join (Segment.single step) (ih (x::dst))

theorem snapshot :
    Runs M O (stage M (.take l) v t [] [])
      (stage M (.erase l) v t [] ((t M.queryStack).map M.queryAlphabet))
      (2*((t M.queryStack).length+1)) := by
  have h := take_all M O l v t (t M.queryStack) []
  simp only [Function.update_eq_self,List.append_nil] at h
  have g := restore_all M O l v t ((t M.queryStack).map M.queryAlphabet).reverse []
  simpa [Function.comp_def,Function.update_eq_self,two_mul] using Segment.join h g

theorem erase_all (q : List Bool) (xs : List (M.Γ M.replyStack)) :
    Runs M O (stage M (.erase l) v (Function.update t M.replyStack xs) [] q)
      (stage M (.more l) v (Function.update t M.replyStack []) [] (true::false::q))
      (xs.length+1) := by
  induction xs with
  | nil =>
    apply Segment.single
    erw [command M O _ _ _ _ _ rfl]
    simp only [instructions,TM2.stepAux,go]
    erw [work]
    simp [bank,Function.update_idem,packet,stage]
    rfl
  | cons x xs ih =>
    have step : (machine M).step O
        (stage M (.erase l) v (Function.update t M.replyStack (x::xs)) [] q) =
        some (stage M (.erase l) v (Function.update t M.replyStack xs) [] q) := by
      erw [command M O _ _ _ _ _ rfl]
      simp only [instructions,TM2.stepAux,go]
      erw [work]
      simp [bank,Function.update_idem,stage]
      rfl
    simpa [Nat.add_comm 1] using! Segment.join (Segment.single step) ih

end NPOracle.CountReplay
