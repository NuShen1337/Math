import Statement.Foundations.FiniteTestIncidence.LocalControl
import Theoretical.Foundations.FiniteTestIncidence.TrialSupport

/-! # The labels of rails and readers in a renamed block -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (r : I → Row W) (j : J)

theorem held_pair (x : Held r) :
    (setup (batch q r)).layout.pair (liftHold q r j x) = (setup r).layout.pair x := by
  rcases x with a|⟨u,b⟩
  · exact reader_pair q r j a
  · rfl

theorem held_host (x : Held r) :
    (setup (batch q r)).layout.host (liftHold q r j x) =
      liftHost q r j ((setup r).layout.host x) := by
  rcases x with a|⟨u,b⟩ <;> rfl

theorem at_reader (x : Held r) (w : Reader.Vertex) :
    (setup (batch q r)).layout.atReader (liftHold q r j x) w =
      liftSite q r j ((setup r).layout.atReader x w) := by
  rw [Layout.atReader,Layout.atReader,held_pair,held_host]
  rcases w with ⟨a,b⟩|i
  · rw [combine,combine]
    split <;> rfl
  · rfl

theorem at_label (x : Label r) (a : Reader.Slot) :
    (setup (batch q r)).layout.label (liftLabel q r j x) a =
      liftSite q r j ((setup r).layout.label x a) := by
  rcases x with u|⟨y,b⟩
  · rfl
  · exact at_reader q r j y (Reader.block b.1 a)

theorem local_occurrence (x : SingleControl r) :
    singleOccurrence (batch q r) (liftSingle q r j x) =
      liftSite q r j (singleOccurrence r x) :=
  at_label q r j x.1 x.2

end BoundaryDomains.Template
