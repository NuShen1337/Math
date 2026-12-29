import Theoretical.Inverse.PrintLanguage.ReadRequests
import Theoretical.Inverse.Timetable.TimesBasic

/-! # The printed row has exactly the requests specified by its word -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {f : ℕ → Mark} {T D : ℕ → ℕ} {W : ℕ → List Action} {c : Cursor}
  {x : Request} {allowed : Request → Prop}

theorem Typed.spelling (h : Typed f T D W) (i : ℕ) (he : encodes (W i) k allowed) :
    Spelling f (start T i) (duration T i) k allowed := by
  constructor
  · rw [← scan_tape,h.word,(erase_pauses _ _).1]
    exact he.1
  intro x
  have hh := read_requests x f (start T i) (duration T i+1)
  rw [read_succ,at_end h.valid.inc,h.quiet,show letters .pause=[] by rfl,
    List.append_nil,h.word,(erase_pauses _ _).2] at hh
  simpa only [Nat.lt_succ_iff] using (he.2 x).trans hh

end BoundaryDomains.Counter
