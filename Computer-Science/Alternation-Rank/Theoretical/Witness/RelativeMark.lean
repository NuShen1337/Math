import Theoretical.Witness.RelativeSearchModel
import Theoretical.Machines.Core.ClockedLayerThreshold

namespace NPOracle.OracleDiagonal.Relative.Search

open ClockedVerifier (accepts)
open Polynomial

variable (O : Oracle) (s : Nat) (w : Word)

private theorem done (b : Bool) (xs : Bank) (t : Nat) :
    accepts (verifierStep mark.code s) O s t ⟨if b then 4 else 5,xs⟩ ↔ b = true := by
  cases b <;> cases t <;> simp [accepts,verifierStep,mark,fetch,value,Arg.eval]

private theorem advance (a : Bool) (b : Bool) (u v : Word)
    (hw : w.length ≤ s) (hu : u.length ≤ s) (hv : v.length+1 ≤ s) :
    (bitStep a).enter s [w,b::u,v] [] = ⟨1,[w,u,v++[a]]⟩ := by
  have h : (v++[a]).length ≤ s := by simpa using hv
  simp [bitStep,Jump.enter,value,Arg.eval,read,List.take_of_length_le hw,
    List.take_of_length_le hu,List.take_of_length_le h]

theorem loop (u v : Word) (t : Nat)
    (size : w.length + v.length + u.length ≤ s) (time : 2*u.length+2 ≤ t) :
    accepts (verifierStep mark.code s) O s t ⟨1,[w,u,v]⟩ ↔
      ∃ z : Word, z.length = u.length ∧ O (w ++ (v ++ z)) = true := by
  induction u generalizing t v with
  | nil =>
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le time
    change accepts _ O s (2+t) _ ↔ _
    rw [Nat.add_comm]
    change ((w++(v++[])).length ≤ s ∧ accepts (verifierStep mark.code s) O s t
      (if O (w++(v++[])) then ⟨4,[w,[],v]⟩ else ⟨5,[w,[],v]⟩)) ↔ _
    rw [List.append_nil]
    have le : (w++v).length ≤ s := by simpa using size
    have d := done O s (O (w++v)) [w,[],v] t
    rw [and_iff_right le]
    cases h : O (w++v) <;> simp [h] at d ⊢ <;> exact d
  | cons b u ih =>
    rw [List.length_cons] at time size
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
    rw [Nat.add_comm] at ht
    subst_vars
    change (accepts (verifierStep mark.code s) O s t ((bitStep true).enter s [w,b::u,v] []) ∨
      accepts (verifierStep mark.code s) O s t ((bitStep false).enter s [w,b::u,v] [])) ↔ _
    have next (a : Bool) := advance s w a b u v (by omega) (by omega) (by omega)
    have again (a : Bool) := ih (v++[a]) t (by simp; omega) (by omega)
    rw [next,next,again,again]
    constructor
    · rintro (⟨z,len,yes⟩|⟨z,len,yes⟩)
      · exact ⟨true::z,by simp [len],by simpa using yes⟩
      · exact ⟨false::z,by simp [len],by simpa using yes⟩
    · rintro ⟨_|⟨a,z⟩,len,yes⟩
      · simp at len
      cases a
      · exact Or.inr ⟨z,by simpa using len,by simpa using yes⟩
      · exact Or.inl ⟨z,by simpa using len,by simpa using yes⟩

theorem request_length (q cut : Nat) : (request q cut).length = 2*q+1 := by
  simp [request,tag]
  omega

theorem verify (q cut : Nat) (lo : 0 < cut) (hi : cut < 2^q) :
    (mark.query (request q cut)).answer O = layerThreshold q cut O := by
  let w := request q cut
  let s := 4 * w.length + 8
  let u := w.tail ++ w.tail
  have len : w.length = 2*q+1 := request_length q cut
  have lu : u.length = 4*q := by simp [u,len]; omega
  have hs : mark.clock.eval w.length = s := by
    simp only [mark,eval_add,eval_mul,eval_ofNat,eval_X,s]
  have init : verifierStep mark.code s ⟨0,[w]⟩ =
      .continueAt ⟨1,[w,u,[]]⟩ := by
    have hw : w.length ≤ s := by unfold s; omega
    have hu : u.length ≤ s := by unfold s; omega
    unfold u at hu
    simp [mark,verifierStep,fetch,Jump.enter,value,Arg.eval,read,u,
      List.take_of_length_le hw,List.take_of_length_le hu]
  rw [← ClockedLayerThreshold.query_answer]
  apply decide_eq_decide.mpr
  change (Verifier.query mark w).truth O ↔ _
  simp only [Verifier.query,ClockedLayerThreshold.query,ClockedVerifier.query_truth,hs,
    ClockedLayerThreshold.initial,ite_eq_right lo.ne',ite_eq_left hi]
  have eq : s = (4*w.length+7)+1 := rfl
  have one : accepts (verifierStep mark.code s) O s s ⟨0,[w]⟩ ↔
      accepts (verifierStep mark.code s) O s (4*w.length+7) ⟨1,[w,u,[]]⟩ := by
    conv => lhs; arg 4; rw [eq]
    rw [accepts,init]
  rw [one,loop O s w u [] _ (by simp only [List.length_nil,lu,s]; omega) (by omega),
    ClockedLayerThreshold.accepts_marks q cut O (4*q) [] (by simp)]
  simp only [lu,List.nil_append,w,request,tag,List.append_assoc,
    List.cons_append,ClockedLayerThreshold.markAddress]

end NPOracle.OracleDiagonal.Relative.Search
