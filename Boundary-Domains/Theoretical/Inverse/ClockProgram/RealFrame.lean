import Theoretical.Foundations.Coefficients.EntryAlgebra
import Statement.Inverse.ClockProgram.RegisterFacts
import Theoretical.Inverse.Pullback.PullMany

/-! # Shifting a tuple preserves its field of entries -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem pull_field {g : Bool → Square d} (hg : ∀ i, Entries F (g i)) (h : Entries F X) :
    Entries F (pull g X) :=
  (((hg false).star.mul h).mul (hg false)).add (((hg true).star.mul h).mul (hg true))

theorem read_field {W : Split (Square d)} (hh : ∀ i, Entries F (W.head i))
    (ht : ∀ i, Entries F (W.tail i)) (h : Entries F X) (n : ℕ) :
    Entries F (readAt W n X) := by
  induction n generalizing X with
  | zero => exact pull_field hh h
  | succ n ih => rw [read_step]; exact ih (pull_field ht h)

theorem trajectory_field {f : Table (Bool × Code V) d} (h : Feasible F f) (n : ℕ) (i : V) :
    Entries F (trajectory (joinPair f) n i) := by
  have he (j : Code V) : Entries F (joinPair f j) :=
    (Entries.add (h (false,j)).2 (h (true,j)).2).smul (F.rational_scalar _)
  exact read_field (W:=split (joinPair f)) (fun j => he (column false j))
    (fun j => he (column true j)) (he (letter i)) n

end BoundaryDomains.Controller
