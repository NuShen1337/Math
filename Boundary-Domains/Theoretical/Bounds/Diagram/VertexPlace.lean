import Statement.Bounds.Panel.PanelEdge

/-! # The two shared vertices are distinct and all remaining answers are private -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I R K : Type} {d s m n : ℕ} {F : Coeff}
  {P Q X Y Z U : Square d} {A B C : Block ℂ d s}

variable (D : Diagram I R K) (l : Link I R K)

theorem endpoints : first D l ≠ Sum.inl (lastAxis D l) := by
  rcases l with r | (i|j) <;> simp [first,lastAxis,D.apart]

theorem place_src : place D l src = .inl (first D l) := by
  simp [place]

theorem place_dst : place D l dst = rail (lastAxis D l) := by
  simp [place,dst,src]

theorem place_answer (r : R) (σ : Bool) : place D (.inl r) (out σ) = answer r σ := by
  simp [place,src,dst,out,answer]

theorem place_injective : Function.Injective (place D l) := by
  intro v w he
  unfold place rail at he
  split_ifs at he <;> simp_all only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,
    Subtype.mk.injEq,true_and,not_false_eq_true]
  all_goals first | exact he | exact False.elim (endpoints D l he)
                  | exact False.elim (endpoints D l he.symm)

theorem place_test {v : Vertex} {j : K} (h : place D l v = test j) : v = src := by
  by_contra e
  unfold place at h
  split_ifs at h <;> simp_all [test,rail]

end BoundaryDomains.Bounds.Panels
