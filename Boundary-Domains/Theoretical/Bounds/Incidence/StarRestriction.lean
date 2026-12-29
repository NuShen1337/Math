import Theoretical.Bounds.Incidence.StarOrbit
import Theoretical.Bounds.Box.FixedPlane

/-! # The root coordinate determines the full range of a private test -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

variable {S : Script I L K} {M : Meters I L s} {Z : Option I → Block ℂ d s}
  {T : Table K d} [Fintype I]

theorem read_shape (hz : Box F Z) (hm : ∀ a l, M a l ∈ unitary (Square s))
    (h : Display (diagram S) F s (plane ∘ Z) T (arrowTable Z M)) (j : K) (i : Option I) :
    (Z i)ᴴ * T j = shape S M j i * ((Z (some (S.root j)))ᴴ * T j) := by
  cases i with
  | none =>
    rw [show shape S M j none = 0 from rfl,Matrix.zero_mul,← zero_row (hz.iso _)]
    exact zero_rev (h.proj _) (h.axes.proj _) (h.spare j)
  | some i =>
    by_cases he : S.root j = i
    · subst i;rw [shape_root,Matrix.one_mul]
    cases hb : S.branch j i with
    | none =>
      rw [shape_blank (Ne.symm he) hb,Matrix.zero_mul,← zero_row (hz.iso _)]
      exact h.support i j ⟨Ne.symm he,hb⟩
    | some p =>
      obtain ⟨σ,a⟩ := p
      rw [shape_branch he hb]
      exact displayed_sign hz hm h (arc he,a) σ j (Or.inl ⟨rfl,by simpa [arc] using hb⟩)

theorem read_test (hz : Box F Z) (hm : ∀ a l, M a l ∈ unitary (Square s))
    (h : Display (diagram S) F s (plane ∘ Z) T (arrowTable Z M)) (j : K) :
    T j = flat (lengthOf S j) (pack Z (shape S M j)) := by
  exact flat_eq (h.proj j) (h.height j) (hz.rebuild (read_shape hz hm h j))
    (active_count S j) (column_gram hz hm S j)

end BoundaryDomains.Bounds.Panels
