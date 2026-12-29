import Theoretical.Foundations.FiniteTestIncidence.CopyIndex

/-! # Trial supports and ordered axis pairs survive variable identifications -/

noncomputable section
namespace BoundaryDomains.Template

open Matrix Program Compiler Short FiniteTest
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I K U : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (q : Stencil V J W) (r : I → Row W) (j : J)

theorem local_support (u : Trial r) :
    trialSupport (batch q r) (liftTrial q r j u) = trialSupport r u := by
  rcases u with a|x|⟨i,b⟩
  · rfl
  · exact same_support (r x.1) (q.wire j) x.2
  · cases b
    · exact same_path (r i) (q.wire j)
    · exact same_ends (r i) (q.wire j)

theorem reader_pair (v : Core r) :
    readerPair (batch q r) (liftCore q r j v) = readerPair r v := by
  rcases v with a|w|x
  · rfl
  · rfl
  · exact copy_pair q r j x

end BoundaryDomains.Template
