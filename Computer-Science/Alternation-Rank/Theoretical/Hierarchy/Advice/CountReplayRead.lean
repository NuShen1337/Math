import Theoretical.Hierarchy.Advice.CountReplayCopy
import Theoretical.Hierarchy.Toda.TodaSharpDigits

namespace NPOracle.CountReplay

open Turing BitOracleTime ThresholdEncoding TodaExistential.Timed
open TodaExistential.Timed.CountAccess
open BitOracleReplace (Segment)

attribute [local instance] FinTM2.kDecidableEq

variable (M : BitValueOracleTime.Machine) (p : Polynomial Nat) (f : List Bool → Nat)
  (l : M.Λ) (v : M.σ) (t : Work M) (q : List Bool)

private def reading (tag : Label M) (flag : Bool) (i : Nat) :=
  stage M tag v (Function.update t M.replyStack
    ((digits (f q) i).map M.replyAlphabet.symm)) [] (flag :: (unary i ++ q))

private theorem gather (k i : Nat) (bound : i+k = p.eval q.length) :
    Runs M (characteristic (stream p f)) (reading M f v t q (.more l) true i)
      (reading M f v t q (.clear l) true (p.eval q.length)) (2*k+1) := by
  induction k generalizing i with
  | zero =>
    simp only [Nat.add_zero] at bound
    subst i
    apply Segment.single
    unfold reading
    erw [request M _ _ _ _ _ rfl]
    rw [stream_more,decide_eq_false (Nat.lt_irrefl _)]
    rfl
  | succ k ih =>
    have hi : i < p.eval q.length := by omega
    have first : (machine M).step (characteristic (stream p f))
        (reading M f v t q (.more l) true i) =
        some (reading M f v t q (.digit l) false i) := by
      unfold reading
      erw [request M _ _ _ _ _ rfl]
      rw [stream_more,decide_eq_true hi]
      simp only [resume,go,TM2.stepAux,packet,bank]
      rfl
    have second : (machine M).step (characteristic (stream p f))
        (reading M f v t q (.digit l) false i) =
        some (reading M f v t q (.more l) true (i+1)) := by
      unfold reading
      erw [request M _ _ _ _ _ rfl]
      rw [stream_digit,digits_succ]
      simp only [resume,go,TM2.stepAux]
      erw [work]
      simp only [packet,bank,Function.update_idem,Function.update_self]
      rfl
    exact Segment.extend (Segment.join (Segment.single first)
      (Segment.join (Segment.single second) (ih (i+1) (by omega)))) (by omega)

private theorem clear (O : List Bool → Bool) (xs : List Bool) :
    Runs M O (stage M (.clear l) v t [] xs) (stage M (.trim l) v t [] []) (xs.length+1) := by
  induction xs with
  | nil =>
    apply Segment.single
    erw [command M _ _ _ _ _ _ rfl]
    simp only [instructions,TM2.stepAux,packet]
    rfl
  | cons x xs ih =>
    have step : (machine M).step O (stage M (.clear l) v t [] (x::xs)) =
        some (stage M (.clear l) v t [] xs) := by
      erw [command M _ _ _ _ _ _ rfl]
      simp only [instructions,TM2.stepAux,packet,bank]
      rfl
    exact Segment.extend (Segment.join (Segment.single step) ih) (by simp; omega)

private theorem strip (O : List Bool → Bool) (xs : List Bool) :
    Runs M O (stage M (.trim l) v (Function.update t M.replyStack
      (xs.map M.replyAlphabet.symm)) [] [])
      (image M (TM2.stepAux (M.resume l) v (Function.update t M.replyStack
        ((BinaryWord.trim xs).map M.replyAlphabet.symm)))) (xs.length+1) := by
  induction xs with
  | nil =>
    apply Segment.single
    erw [command M _ _ _ _ _ _ rfl]
    simp only [instructions,TM2.stepAux,bank,Function.update_self,List.map_nil]
    exact congrArg some (perform M _ _ _)
  | cons x xs ih =>
    cases x with
    | false =>
      have step : (machine M).step O (stage M (.trim l) v (Function.update t M.replyStack
          ((false::xs).map M.replyAlphabet.symm)) [] []) =
          some (stage M (.trim l) v (Function.update t M.replyStack
            (xs.map M.replyAlphabet.symm)) [] []) := by
        erw [command M _ _ _ _ _ _ rfl]
        simp [instructions,TM2.stepAux,bank]
        erw [work]
        rw [Function.update_idem]
        rfl
      exact Segment.extend (Segment.join (Segment.single step) ih) (by simp; omega)
    | true =>
      refine Segment.extend (Segment.single ?_) (Nat.le_add_left 1 _)
      erw [command M _ _ _ _ _ _ rfl]
      simp [instructions,TM2.stepAux,bank,BinaryWord.trim]
      exact congrArg some (perform M _ _ _)

/-- The price of a whole answer includes copying the query and clearing
both the old answer and the temporary query stack. -/
theorem invoke (fits : ∀ w : List Bool, f w < 2 ^ p.eval w.length) (ask : M.calls l = true) :
    let word := (t M.queryStack).map M.queryAlphabet
    Runs M (characteristic (stream p f)) (stage M (.main l) v t [] [])
      (image M (TM2.stepAux (M.resume l) v (Function.update t M.replyStack
        ((reply f word).map M.replyAlphabet.symm))))
      ((t M.replyStack).length + 3*word.length + 4*p.eval word.length + 9) := by
  intro word
  let O := characteristic (stream p f)
  let h := p.eval word.length
  let xs := digits (f word) h
  have first : (machine M).step O (stage M (.main l) v t [] []) =
      some (stage M (.take l) v t [] []) := by
    erw [command M _ _ _ _ _ _ rfl]
    simp only [instructions,ask,↓reduceIte]
    rfl
  have pre := Segment.join (Segment.single first) (snapshot M O l v t)
  have er := erase_all M O l v t word (t M.replyStack)
  rw [Function.update_eq_self] at er
  have mid := gather M p f l v t word h 0 (Nat.zero_add h)
  have cl := clear M l v (Function.update t M.replyStack (xs.map M.replyAlphabet.symm))
    O (true :: (unary h ++ word))
  have st := strip M l v t O xs
  rw [show BinaryWord.trim xs = reply f word from canonical _ _ (fits word)] at st
  have a : (true :: (unary h ++ word)).length = h+1+word.length+1 := by
    simp [unary_length]
  have b : xs.length = h := by simp [xs,digits]
  have c : (t M.queryStack).length = word.length := (List.length_map ..).symm
  refine Segment.extend (Segment.join (Segment.join pre er) (Segment.join mid
    (Segment.join cl st))) ?_
  change _ ≤ _ + _ + 4*h + 9
  omega

end NPOracle.CountReplay
