import Theoretical.Hierarchy.Advice.PrefixSearchModel
import Theoretical.Machines.Core.ThresholdEncoding
import Theoretical.Witness.AdaptiveCoupling
import Theoretical.Witness.WitnessProbability

namespace NPOracle.PrefixSearch.Task

open BitOracleTime SATQueryCertificate ThresholdEncoding

variable (R : Task) (w : List Bool)

private theorem request_inj {v : List Bool} {i j : Nat} {a b : List Bool}
    (e : request w i a = request v j b) : w = v ∧ i = j ∧ a = b := by
  have r := congrArg readUnary e
  simp only [request,frame,List.append_assoc,readUnary_encode,Option.some.injEq,Prod.mk.injEq] at r
  have t := congrArg (List.take w.length) r.2
  rw [List.take_left, r.1, List.take_left] at t
  subst v
  have q := congrArg readUnary (List.append_cancel_left r.2)
  simpa only [readUnary_encode,Option.some.injEq,Prod.mk.injEq,true_and] using q

theorem request_iff {k : Nat} {s : List Bool} (h : k + 1 + s.length = R.width w) :
    R.extendible (request w k s) ↔ R.Extends w k (false :: s) := by
  constructor
  · rintro ⟨v,i,a,e,_,valid⟩
    obtain ⟨rfl,rfl,rfl⟩ := request_inj w e
    exact valid
  · exact fun valid => ⟨w,k,s,rfl,h,valid⟩

theorem lengths (O : List Bool → Bool) (k : Nat) (s : List Bool) :
    ((grow w k s).eval O).length = k + s.length ∧
    ((grow w k s).trace O).length = k ∧
    ∀ a ∈ (grow w k s).trace O, a.length = w.length + 1 + w.length + (k + s.length) := by
  induction k generalizing s with
  | zero => simp [grow,OracleDecision.eval,OracleDecision.trace]
  | succ k ih =>
    let t := (!(O (request w k s))) :: s
    obtain ⟨out,calls,each⟩ := ih t
    rw [grow,OracleDecision.eval,OracleDecision.trace]
    have e : k + t.length = k + 1 + s.length := by simp only [t,List.length_cons]; omega
    refine ⟨out.trans e,by rw [List.length_cons,calls],fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · simp only [request,frame,List.length_append,unary_length]

    · rw [each a ha,e]

theorem tree_size (O : List Bool → Bool) :
    ((R.tree w).eval O).length = R.width w ∧
    ((R.tree w).trace O).length = R.width w ∧
    ∀ a ∈ (R.tree w).trace O, a.length = R.size w :=
  lengths w O (R.width w) []

private theorem next {k : Nat} {s : List Bool} (valid : R.Extends w (k+1) s) :
    ∃ b, R.Extends w k (b :: s) := by
  obtain ⟨u,len,ok⟩ := valid
  induction u using List.reverseRecOn with
  | nil => simp at len
  | append_singleton u b _ =>
    refine ⟨b,u,by simpa using len,?_⟩
    simpa using ok

theorem exact_search {k : Nat} {s : List Bool} (h : k + s.length = R.width w)
    (valid : R.Extends w k s) :
    R.check w ((grow w k s).eval (characteristic R.extendible)) = true := by
  induction k generalizing s with
  | zero =>
    obtain ⟨u,len,ok⟩ := valid
    rw [List.eq_nil_of_length_eq_zero len,List.nil_append] at ok
    exact ok
  | succ k ih =>
    let O := characteristic R.extendible
    have iff : O (request w k s) = true ↔ R.Extends w k (false :: s) :=
      (@decide_eq_true_iff _ (Classical.propDecidable _)).trans (R.request_iff w h)
    rw [grow,OracleDecision.eval]
    refine ih (by simp only [List.length_cons]; omega) ?_
    change R.Extends w k ((!O (request w k s)) :: s)
    cases e : O (request w k s) with
    | true => exact iff.mp e
    | false =>
      obtain ⟨b,hb⟩ := R.next w valid
      cases b with
      | true => exact hb
      | false => exact False.elim (Bool.false_ne_true (e.symm.trans (iff.mpr hb)))

variable {b : Bool}

theorem safe (sound : R.Sound w b) (O : List Bool → Bool) :
    R.trial w O = none ∨ R.trial w O = some b := by
  unfold trial
  dsimp only
  split
  · exact Or.inr (sound _ (R.tree_size w O).1 (by assumption))
  · exact Or.inl rfl

theorem complete (total : R.Total w) (sound : R.Sound w b) :
    R.trial w (characteristic R.extendible) = some b := by
  have valid : R.Extends w (R.width w) [] := by simpa [Extends,Total] using total
  have ok := R.exact_search w (s := []) (k := R.width w) rfl valid
  unfold trial tree
  simp only [ok,ite_true]
  exact sound _ (R.tree_size w _).1 ok

/-- A single tape may be reused across all prefix calls. The union
bound is taken over the trace under the exact extension predicate. -/
theorem failure {Ω : Type} [Fintype Ω] (total : R.Total w) (sound : R.Sound w b)
    (simulate : Ω → List Bool → Bool)
    (h : ∀ a : List Bool, a.length = R.size w →
      3 * R.width w * eventCount Ω (fun z => simulate z a ≠ characteristic R.extendible a) ≤ Fintype.card Ω) :
    3 * eventCount Ω (fun z => R.trial w (simulate z) = none) ≤ Fintype.card Ω := by
  let O := characteristic R.extendible
  have shape := R.tree_size w O
  have per (a) (ha : a ∈ (R.tree w).trace O) :
      3 * R.width w * eventCount Ω (fun z => O a ≠ simulate z a) ≤ 1 * Fintype.card Ω := by
    rw [one_mul]
    exact (Nat.mul_le_mul_left _ (eventCount_mono fun _ e => Ne.symm e)).trans (h a (shape.2.2 a ha))
  have bound := adaptive_coupling (R.tree w) O simulate (3 * R.width w) (fun _ => 1) per
  have sub : eventCount Ω (fun z => R.trial w (simulate z) = none) ≤
      eventCount Ω (fun z => (R.tree w).eval O ≠ (R.tree w).eval (simulate z)) := by
    apply eventCount_mono
    intro z hz same
    have eq : R.trial w O = R.trial w (simulate z) := by unfold trial; rw [same]
    exact Option.some_ne_none b ((R.complete w total sound).symm.trans (eq.trans hz))
  have sum1 (xs : List (List Bool)) : (xs.map (fun _ => 1 : List Bool → Nat)).sum = xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_comm]
  rw [sum1,shape.2.1,Nat.mul_comm 3 (R.width w),Nat.mul_assoc] at bound
  exact (Nat.mul_le_mul_left 3 sub).trans (Nat.le_of_mul_le_mul_left bound (Nat.succ_pos _))

end NPOracle.PrefixSearch.Task
