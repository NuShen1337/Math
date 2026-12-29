import Theoretical.Inverse.CommonKernel.OccurrenceIdentity
import Statement.Inverse.CommonKernel.JointAddresses

/-! # Predecessors and the reader recurrence, including inverse and empty words -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

theorem parent_ne (t : Step L) : parent t ≠ some t := by
  unfold parent
  split
  · intro e
    have h := congrArg (fun a : Step L => a.2.2.val) (Option.some.inj e)
    exact Nat.succ_ne_self _ h
  · exact nofun

theorem ends_ne (t : Step L) : fromPlace t ≠ toPlace t := by
  unfold fromPlace toPlace
  split
  · exact (parent_ne t).symm
  · exact parent_ne t

theorem final_inj (L : J → Expr V) (j : J) : Function.Injective (endAt L j) := by
  intro a b e
  simp [endAt,pos,final] at e
  exact e.1

theorem original_mem {X : Table V d} (hx : Feasible .complex X) (i : Option V) :
    original X i ∈ unitary (Square d) := by
  cases i with
  | none => exact one_mem _
  | some i => exact (hx i).1

theorem run_mem {X : Table V d} (hx : Feasible .complex X) (a : Place L) :
    runWord X a ∈ unitary (Square d) := by
  cases a with
  | none => exact one_mem _
  | some t => exact Short.word_mem _ hx

theorem letter_read (X : Table V d) (a : Short.Letter V) :
    (Short.letter a).read X = if a.2 then star (X a.1) else X a.1 := by
  rcases a with ⟨i,_|_⟩ <;> rfl

theorem run_step (X : Table V d) (t : Step L) :
    runWord X (some t) = action X t * runWord X (parent t) := by
  by_cases h : t.2.2.val < (letters t.2.1).length
  · rw [runWord,List.drop_eq_getElem_cons h,Short.wordValue,letter_read]
    simp [action,flip,signal,item,parent,h,runWord,original]
  · simp [runWord,List.drop_eq_nil_of_le (le_of_not_gt h),Short.wordValue,action,
      flip,signal,item,parent,h,original]

theorem run_end (X : Table V d) (j : J) (c : Copy (L j)) :
    runWord X (some (final L j c)) = Short.wordValue X (letters c) := by
  simp [runWord,final]

end BoundaryDomains.Common
