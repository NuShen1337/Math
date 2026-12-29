import Theoretical.Inverse.PrintLanguage.AppendTrace
import Theoretical.Inverse.FiniteControl.WindowFacts

/-! # Tape prefixes and cursor observations -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {f : ℕ → Mark} {T D : ℕ → ℕ} {W : ℕ → List Action} {c : Cursor}
  {x : Request} {allowed : Request → Prop}

theorem read_succ (f : ℕ → Mark) (a n : ℕ) :
    readWord f a (n+1)=readWord f a n ++ letters (f (a+n)).act := by
  simp [readWord,slice_end]

theorem scan_tape (f : ℕ → Mark) (a n : ℕ) : scan initial (readWord f a n)=observe f a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [read_succ,scan_append,ih,scan_letters,observe]

theorem report_succ (f : ℕ → Mark) (a n : ℕ) :
    report initial (readWord f a (n+1))=
      report initial (readWord f a n) ++ offer (query f a n) := by
  rw [read_succ,report_append,scan_tape,report_letters,query]

end BoundaryDomains.Counter
