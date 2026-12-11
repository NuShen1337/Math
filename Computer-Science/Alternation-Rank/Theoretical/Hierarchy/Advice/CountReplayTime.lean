import Theoretical.Hierarchy.Advice.CountReplayRead
import Theoretical.Machines.Core.StackRunSize
import Theoretical.Machines.SAT.RawSATBatch

namespace NPOracle.CountReplay

open Turing BitOracleTime ThresholdEncoding TodaExistential.Timed
open TodaExistential.Timed.CountAccess
open BitOracleReplace (Segment)

attribute [local instance] FinTM2.kDecidableEq

variable (M : BitValueOracleTime.Machine) (p : Polynomial Nat) (f : List Bool → Nat)

open StackRunSize Polynomial

private def pushes :=
  let _ := M.ΛFin
  Finset.univ.sup (fun l : M.Λ => max (pushBound (M.m l)) (pushBound (M.resume l)))

private theorem push_le (l : M.Λ) :
    max (pushBound (M.m l)) (pushBound (M.resume l)) ≤ pushes M := by
  let _ := M.ΛFin
  exact Finset.le_sup (f := fun j : M.Λ => max (pushBound (M.m j))
    (pushBound (M.resume j))) (Finset.mem_univ l)

private theorem source_step (fits : ∀ w : List Bool, f w < 2 ^ p.eval w.length)
    {a b : M.Config} (step : M.step (reply f) a = some b)
    (m cap : Nat) (small : ∀ q ∈ (asked M a).toList, q.length ≤ m)
    (room : (a.stk M.replyStack).length ≤ cap) :
    Runs M (characteristic (stream p f)) (image M a) (image M b)
      (cap + 3*m + 4*p.eval m + 9) ∧
    (b.stk M.replyStack).length ≤ (a.stk M.replyStack).length + (p.eval m + pushes M) := by
  obtain ⟨tag,v,t⟩ := a
  cases tag with
  | none => cases step
  | some l =>
    change (t M.replyStack).length ≤ cap at room
    have pushes_le := push_le M l
    cases ask : M.calls l with
    | false =>
      change (if M.calls l then _ else (some (TM2.stepAux (M.m l) v t) : Option M.Config)) =
        some b at step
      simp only [ask,Bool.false_eq_true,↓reduceIte] at step
      obtain rfl := Option.some.inj step
      constructor
      · refine Segment.extend (Segment.single ?_) (by omega)
        change (machine M).step _ (stage M (.main l) v t [] []) = _
        erw [command M _ _ _ _ _ _ rfl]
        simp only [instructions,ask,Bool.false_eq_true,↓reduceIte]
        exact congrArg some (perform M _ _ _)
      · exact (aux_length (M.m l) v t M.replyStack).trans
          (Nat.add_le_add_left ((le_max_left _ _).trans (pushes_le.trans (Nat.le_add_left _ _))) _)
    | true =>
      let q := (t M.queryStack).map M.queryAlphabet
      let u := Function.update t M.replyStack ((reply f q).map M.replyAlphabet.symm)
      have h : (some (TM2.stepAux (M.resume l) v u) : Option M.Config) = some b := by
        simpa only [BitValueOracleTime.Machine.step,ask,↓reduceIte,u,q] using step
      obtain rfl := Option.some.inj h
      have len : q.length ≤ m := small q (by simp [asked,ask,q])
      have width : p.eval q.length ≤ p.eval m := RawSATBatch.nat_polynomial_eval_monotone p len
      constructor
      · apply Segment.extend (invoke M p f l v t fits ask)
        change (t M.replyStack).length + 3*q.length + 4*p.eval q.length + 9 ≤ _
        omega
      · have size : (u M.replyStack).length ≤ p.eval m := by
          simpa [u] using (reply_length fits q).trans width
        exact (aux_length (M.resume l) v u M.replyStack).trans
          ((Nat.add_le_add size ((le_max_right _ _).trans pushes_le)).trans (Nat.le_add_left _ _))

private theorem along (fits : ∀ w : List Bool, f w < 2 ^ p.eval w.length)
    {a b : M.Config} {k : Nat} {qs : List (List Bool)}
    (trace : Trace (M.step (reply f)) (asked M) a b k qs)
    (m cap : Nat) (small : ∀ q ∈ qs, q.length ≤ m)
    (room : (a.stk M.replyStack).length + k*(p.eval m + pushes M) ≤ cap) :
    Runs M (characteristic (stream p f)) (image M a) (image M b)
      (k * (cap + 3*m + 4*p.eval m + 9)) := by
  induction trace with
  | refl =>
    rw [Nat.zero_mul]
    exact ⟨⟨⟨0,rfl⟩,le_rfl⟩⟩
  | @next a b c k qs step rest ih =>
    simp only [List.forall_mem_append] at small
    rw [Nat.succ_mul] at room
    obtain ⟨run,growth⟩ := source_step M p f fits step m cap small.1 (by omega)
    rw [Nat.succ_mul,Nat.add_comm]
    exact Segment.join run (ih small.2 (by omega))

private theorem finish (O : List Bool → Bool) {d : M.Config} (halt : d.l = none) :
    (machine M).step O (image M d) = some ⟨none,(d.var,none),bank M d.stk [] []⟩ := by
  unfold image
  rw [halt]
  rfl

open BitMachineCompose (init_at init_else)

private theorem initial_length (w : List Bool) :
    ((initList M.toFinTM2 (w.map M.inputAlphabet.symm)).stk M.replyStack).length ≤ w.length := by
  generalize M.replyStack = k
  by_cases eq : k = M.k₀
  · subst k
    rw [init_at,List.length_map]
  · rw [init_else _ _ eq]
    exact Nat.zero_le _

/-- The source clock is used only on the exact oracle. No promise
about the behavior of the program on erroneous replies is needed. -/
theorem compile (fits : ∀ w : List Bool, f w < 2 ^ p.eval w.length)
    {time : Polynomial Nat} {L : List Bool → Prop} (h : Decides M f time L) :
    ∃ clock : Polynomial Nat, ComputesIn (machine M) (stream p f) clock
      (fun w => [characteristic L w]) := by
  let cap := X + time * (p.comp time + C (pushes M))
  refine ⟨time * (cap + 3*time + 4*p.comp time + 9) + 1,fun w => ?_⟩
  obtain ⟨d,qs,⟨k,hk,trace⟩,small,halt,out⟩ := h w
  have room := Nat.add_le_add (initial_length M w)
    (Nat.mul_le_mul_right (p.eval (time.eval w.length) + pushes M) hk)
  have run := along M p f fits trace _ _ small room
  have done := Segment.join run (Segment.single (finish M _ halt))
  rw [← start] at done
  refine ⟨_,Segment.extend done ?_,rfl,out⟩
  simp only [cap,eval_add,eval_mul,eval_ofNat,eval_X,eval_comp,eval_C,eval_one]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hk) le_rfl

end NPOracle.CountReplay
