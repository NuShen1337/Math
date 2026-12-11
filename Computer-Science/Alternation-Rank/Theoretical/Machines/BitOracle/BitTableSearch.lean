import Theoretical.Machines.BitOracle.BitWriterState
import Theoretical.Machines.BitOracle.BitDigits

namespace NPOracle.BitEmit

variable {X : Type} {s w v : X → List Bool} {n : X → Nat} {xs : X → List (List Bool)}

theorem Tests.beq {p q : X → Bool} (hp : Tests s p) (hq : Tests s q) :
    Tests s (fun a => p a == q a) :=
  (hp.xor hq).not.same fun a => by cases p a <;> cases q a <;> rfl

theorem Writes.equalWord (hw : Writes s w) (hv : Writes s v) :
    Tests s (fun a => decide (w a = v a)) := by
  let k := fun a => (w a).length
  let test := fun a (i : Fin (k a)) => (w a)[i.val]?.getD false == (v a)[i.val]?.getD false
  have col := Counts.column s k
  have each := Tests.every hw.length test (((hw.row k).bit col).beq ((hv.row k).bit col))
  refine ((hw.length.equal hv.length).and each).same fun a => Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true,decide_eq_true_eq,test,beq_iff_eq]
  constructor
  · rintro ⟨h,e⟩
    refine List.ext_getElem h fun i hi hj => ?_
    simpa only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some]
      using e ⟨i,hi⟩
  · intro e
    simp [e]

private theorem leading (u : List Bool) (ls : List (List Bool)) :
    (indexOnes.apply false (ls.map (fun x => !decide (x = u)))).length = ls.idxOf u := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x = u
    · subst x
      rw [List.map_cons,decide_eq_true rfl,Bool.not_true]
      have h := first_ones 0 (xs.map (fun y => !decide (y = u)))
      rw [show indexOnes.apply false (false :: xs.map (fun y => !decide (y = u))) = [] from h]
      simp
    · rw [List.map_cons,decide_eq_false e,Bool.not_false,List.idxOf_cons_ne _ e]
      exact congrArg Nat.succ ih

/-- Locate the first occurrence. An absent key returns the table length. -/
theorem Writes.findWord (ht : Writes s (fun a => table (xs a)))
    (hl : Counts s (fun a => (xs a).length)) (hw : Writes s w) :
    Counts s (fun a => (xs a).idxOf (w a)) := by
  let k := fun a => (xs a).length
  let neq := fun a (i : Fin (k a)) => !decide ((xs a).get i = w a)
  have word := (Writes.lookupFrame (xs := fun z : Rows k => xs z.1)
    (ht.row k) (Counts.column s k) (fun z => z.2.isLt))
  have bits := Writes.digits hl neq ((word.equalWord (hw.row k)).not)
  refine bits.ones.same fun a => ?_
  have e : List.ofFn (neq a) = (xs a).map (fun x => !decide (x = w a)) := by
    have h := congrArg (List.map (fun x => !decide (x = w a))) (List.ofFn_get (xs a))
    rw [List.map_ofFn] at h
    exact h
  rw [e,leading]

theorem Writes.wordAt (ht : Writes s (fun a => table (xs a)))
    (hl : Counts s (fun a => (xs a).length)) (hi : Counts s n) :
    Writes s (fun a => (xs a)[n a]?.getD []) := by
  refine Writes.decideCases (hi.lt hl) ?_ ?_
  · refine (Writes.lookupFrame (xs := fun a => xs a.val) (ht.reindex Subtype.val)
      (hi.reindex Subtype.val) (fun a => a.property)).eq fun a => ?_
    rw [List.getElem?_eq_getElem a.property,Option.getD_some]
  · exact (Writes.fixed _ []).eq fun a => by rw [List.getElem?_eq_none (Nat.le_of_not_lt a.property)]; rfl

end NPOracle.BitEmit
