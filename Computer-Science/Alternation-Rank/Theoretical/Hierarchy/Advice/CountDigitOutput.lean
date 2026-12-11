import Theoretical.Hierarchy.Advice.CountDigitStep

namespace NPOracle.CountDigit

open Turing StateTransition BitOracleTime BitOracleReplay BitOracleCount
open BitOracleReplace (Segment)

variable (M : Machine) (O : List Bool → Bool) (v : M.base.σ)

private theorem reverse (w : Work M) (i : Nat) (rev : List Bool)
    (xs : List (M.base.Γ M.base.k₁)) (hw : w M.base.k₁ = xs) :
    ∃ u, Runs M O (stage M .reverse v w i rev)
      (stage M .skip v u i ((xs.map M.outputAlphabet).reverse ++ rev)) (xs.length + 1) := by
  let _ := M.base.kDecidableEq
  induction xs generalizing w rev with
  | nil =>
    refine ⟨Function.update w M.base.k₁ [],Segment.single ?_⟩
    unfold stage
    erw [command M O]
    simp only [control,TM2.stepAux,go,digit]
    erw [work]
    simp only [bank,hw]
    rfl
  | cons x xs ih =>
    let u := Function.update w M.base.k₁ xs
    have step : (machine M).step O (stage M .reverse v w i rev) =
        some (stage M .reverse v u i (M.outputAlphabet x :: rev)) := by
      unfold stage
      erw [command M O]
      simp only [control,TM2.stepAux,go,digit]
      erw [work]
      simp only [bank,hw,scratch]
      rfl
    obtain ⟨z,run⟩ := ih u (M.outputAlphabet x :: rev) (Function.update_self _ _ _)
    have full := Segment.join (Segment.single step) run
    rw [show 1+(xs.length+1) = xs.length+1+1 by omega] at full
    refine ⟨z,?_⟩
    rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact full

private theorem skip (w : Work M) (i : Nat) (xs : List Bool) :
    ∃ d : Cfg M, Runs M O (stage M .skip v w i xs) d (i+1) ∧
      d.l = none ∧ d.stk (.inr false) = [xs[i]?.getD false] := by
  induction i generalizing xs with
  | zero =>
    let d := TM2.stepAux (control M .skip) (v,none) (bank M w [] xs)
    refine ⟨d,Segment.single (command M O .skip (v,none) (bank M w [] xs)),?_,?_⟩
    · rfl
    · cases xs <;> rfl
  | succ i ih =>
    have step : (machine M).step O (stage M .skip v w (i+1) xs) =
        some (stage M .skip v w i xs.tail) := by
      unfold stage
      erw [command M O]
      simp only [control,TM2.stepAux,go,List.replicate_succ,bank,index,scratch]
      rfl
    obtain ⟨d,run,stop,out⟩ := ih xs.tail
    have full := Segment.join (Segment.single step) run
    rw [show 1+(i+1) = i+1+1 by omega] at full
    exact ⟨d,full,stop,by simpa only [List.getElem?_tail] using out⟩

theorem decoded (xs : List Bool) (i : Nat) :
    (decode xs).testBit i = xs.reverse[i]?.getD false := by
  induction xs using List.reverseRecOn generalizing i with
  | nil => simp [decode]
  | append_singleton xs b ih =>
    have h : decode (xs ++ [b]) = 2 * decode xs + b.toNat := by
      simp [decode,List.foldl_append]
    rw [h,List.reverse_append,List.reverse_singleton,List.singleton_append]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      cases b <;> simp [Nat.add_mod]
    | succ i =>
      have e : (2 * decode xs + b.toNat) / 2 = decode xs := by
        cases b <;> simp
        omega
      rw [Nat.testBit_succ,e,ih]
      rfl

theorem exit (c : M.base.Cfg) (halt : c.l = none) (i : Nat) (xs : List Bool)
    (out : (c.stk M.base.k₁).map M.outputAlphabet = xs) :
    ∃ d : Cfg M, Runs M O (image M i c) d (xs.length + 1 + (i + 1)) ∧
      d.l = none ∧ d.stk (.inr false) = [(decode xs).testBit i] := by
  have h : image M i c = stage M .reverse c.var c.stk i [] := by
    unfold image
    rw [halt]
    rfl
  obtain ⟨u,r⟩ := reverse M O c.var c.stk i [] _ rfl
  rw [out,List.append_nil] at r
  obtain ⟨d,s,done,val⟩ := skip M O c.var u i xs.reverse
  have eq : (c.stk M.base.k₁).length = xs.length := by rw [← out,List.length_map]
  rw [h,decoded,← eq]
  exact ⟨d,Segment.join r s,done,val⟩

end NPOracle.CountDigit
