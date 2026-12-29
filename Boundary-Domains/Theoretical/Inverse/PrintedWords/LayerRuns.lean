import Theoretical.Inverse.FiniteControl.MachineJourney
import Theoretical.Inverse.PrintedWords.ClockBounds

/-! # Absolute machine states at the start of every row -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {D : ℕ → ℕ} {W : ℕ → List Action} {S : ℕ → File}

theorem Stream.at_start (h : Stream p D W S) (i : ℕ) :
    (engine p).state (start (dates S) i)=snapshot (close (block p)) none (S i) := by
  induction i with
  | zero => rw [h.zero]; rfl
  | succ i ih =>
    have ht := (frame (h.run i) ih).1
    rw [start,date_eq,show start (dates S) i+(span S i+1)+1 =
      start (dates S) i+(span S i+2) by omega]
    exact ht

theorem Stream.tape (h : Stream p D W S) (i : ℕ) :
    ∃ l : List Action, l.length=span S i ∧ l.flatMap letters=(W i).flatMap letters ∧
    slice (printer p) (start (dates S) i) (span S i+2)=firstMark :: (l.map plain ++ [lastMark]) := by
  exact (frame (h.run i) (h.at_start i)).2

end BoundaryDomains.Counter
