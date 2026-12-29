import Statement.Foundations.FiniteDecision.CircuitImages

/-! # Uniqueness of a row from the ordered list of its words -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem row_identity_of_lists {p q : Row V} (h : List.ofFn p.word = List.ofFn q.word) :
    p = q := by
  obtain ⟨n,hn,f,hf,hb⟩ := p
  obtain ⟨k,hk,g,hg,ha⟩ := q
  dsimp only at h
  have hl := congrArg List.length h
  simp only [List.length_ofFn] at hl
  subst k
  obtain rfl := List.ofFn_inj.mp h
  rfl

theorem rows_unique {p : Inversion} {r r' : Rows p}
    (h : ∀ j, List.ofFn (r j).word = (rows (presentation p.clause))[j].letters)
    (h' : ∀ j, List.ofFn (r' j).word = (rows (presentation p.clause))[j].letters) :
    r = r' := by
  funext j
  exact row_identity_of_lists ((h j).trans (h' j).symm)

theorem layout_unique {p : Inversion} (r : Rows p) {H K : SimpleGraph (GlobalGraph r)}
    (h : ∀ x y, H.Adj x y ↔ globalEdge r x y ∨ globalEdge r y x)
    (h' : ∀ x y, K.Adj x y ↔ globalEdge r x y ∨ globalEdge r y x) :
    H = K := by
  ext x y
  exact (h x y).trans (h' x y).symm

end BoundaryDomains.FiniteTest
