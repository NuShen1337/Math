import Theoretical.Bounds.Incidence.StarOrbit
import Theoretical.Bounds.Box.FixedPlane

/-! # The column projection meets each required support and sign test -/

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

omit [Fintype I] in
theorem obeys_port (he : obeys S M) (r : Port I L) (σ : Bool) (j : K)
    (ha : (diagram S).requirePort r σ j) :
    shape S M j (some r.1.val.2) =
      Reader.flip (!σ) (M r.1 r.2) * shape S M j (some r.1.val.1) := by
  rcases ha with ⟨h₁,h₂⟩|⟨rfl,h₁⟩
  · obtain ⟨⟨⟨i,l⟩,h⟩,a⟩ := r
    change i = S.root j at h₁
    subst i
    change S.branch j l = some (!σ,a) at h₂
    change shape S M j (some l) =
      Reader.flip (!σ) (M (arc h) a) * shape S M j (some (S.root j))
    rw [shape_branch h h₂,shape_root,Matrix.mul_one]
  · exact he r j h₁

theorem write_port (hz : Box F Z) (hm : ∀ a l, M a l ∈ unitary (Square s))
    (he : obeys S M) (r : Port I L) (σ : Bool) (j : K)
    (ha : (diagram S).requirePort r σ j) :
    graph (plane (Z (some r.1.val.1))) (plane (Z (some r.1.val.2))) (arrowTable Z M r) σ *
      flat (lengthOf S j) (pack Z (shape S M j)) = 0 := by
  rw [flat_annihilate (active_count S j) (column_gram hz hm S j)]
  have h := read_sign hz hm r (!σ) (pack Z (shape S M j))
  rw [Bool.not_not,hz.coord,hz.coord] at h
  exact h.mpr (obeys_port he r σ j ha)

end BoundaryDomains.Bounds.Panels
