import Statement.Inverse.CounterCode.RequestTrace

/-! # Concatenation and silent steps -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem scan_append (c : Cursor) (w w' : List Action) :
    scan c (w++w')=scan (scan c w) w' := by
  induction w generalizing c with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,scan,ih]

theorem report_append (c : Cursor) (w w' : List Action) :
    report c (w++w')=report c w ++ report (scan c w) w' := by
  induction w generalizing c with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,report,scan,ih,List.append_assoc]

theorem scan_letters (c : Cursor) (x : Action) : scan c (letters x)=advance c x := by
  by_cases hx : x=.pause
  · subst x; rfl
  simp [letters,hx,scan]

theorem report_letters (c : Cursor) (x : Action) : report c (letters x)=offer (see c x) := by
  by_cases hx : x=.pause
  · subst x; rfl
  simp [letters,hx,report]

theorem erase_pauses (c : Cursor) (w : List Action) :
    scan c (w.flatMap letters)=scan c w ∧ report c (w.flatMap letters)=report c w := by
  induction w generalizing c with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [List.flatMap_cons,report_append,scan_append,report_letters,scan_letters,scan,report]
    rw [(ih _).1,(ih _).2]
    exact ⟨rfl,rfl⟩

end BoundaryDomains.Counter
