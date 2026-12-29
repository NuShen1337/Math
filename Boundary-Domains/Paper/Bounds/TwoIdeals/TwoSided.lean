import Paper.Bounds.TwoIdeals.RankInclusion

/-! # Two self-adjoint two-sided ideals of the bounded product -/

noncomputable section
namespace BoundaryDomains.Bounds.TwoIdeals

open Finset Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}
variable {A B : Family D}

theorem two_ideals (D : Tower) :
    ∃ I J : Ideal (Family D), I ≤ J ∧ I.IsTwoSided ∧ J.IsTwoSided ∧
      (∀ A : Family D, A ∈ I ↔ D.null A.val) ∧
      (∀ A : Family D, A ∈ J ↔ TraceNull A) ∧
      (∀ A : Family D, A ∈ I → star A ∈ I) ∧
      (∀ A : Family D, A ∈ J → star A ∈ J) := by
  let I : Ideal (Family D) := {
    carrier := {A | D.null A.val}
    zero_mem' := D.null_zero
    add_mem' := fun ha hb => Tower.null.add ha hb
    smul_mem' := fun B _ ha => Tower.null.left ha B.val }
  let J : Ideal (Family D) := {
    carrier := {A | TraceNull A}
    zero_mem' := trace_zero D
    add_mem' := fun ha hb => TraceNull.add ha hb
    smul_mem' := fun B _ ha => TraceNull.left ha B }
  refine ⟨I,J,fun {_} ha => of_rank ha,⟨fun B ha => Tower.null.right ha B.val⟩,
    ⟨fun B ha => TraceNull.right ha B⟩,?_,?_,?_,?_⟩
  · intro A
    exact Iff.rfl
  · intro A
    exact Iff.rfl
  · intro A ha
    exact Tower.null.adjoint ha
  · intro A ha
    exact TraceNull.adjoint ha

end BoundaryDomains.Bounds.TwoIdeals
