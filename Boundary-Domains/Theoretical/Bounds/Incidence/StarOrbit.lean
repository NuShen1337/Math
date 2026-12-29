import Theoretical.Bounds.Incidence.StarGram
import Theoretical.Bounds.Box.BoxCoordinates

/-! # A port reads precisely one signed row equation -/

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

theorem arrow_axis (hz : Box F Z) (hm : ∀ a l, M a l ∈ unitary (Square s))
    (r : Port I L) :
    AxisMap (plane (Z (some r.1.val.1))) (plane (Z (some r.1.val.2))) (arrowTable Z M r) := by
  exact transport_map (hz.iso _) (hz.iso _) (hm _ _)

theorem read_sign (hz : Box F Z) (hm : ∀ a l, M a l ∈ unitary (Square s))
    (r : Port I L) (σ : Bool) (B : Block ℂ d n) :
    graph (plane (Z (some r.1.val.1))) (plane (Z (some r.1.val.2))) (arrowTable Z M r) (!σ) * B = 0 ↔
    (Z (some r.1.val.2))ᴴ * B =
      Reader.flip σ (M r.1 r.2) * ((Z (some r.1.val.1))ᴴ * B) := by
  exact port_eq (hz.iso _) (arrow_axis hz hm r)
    (hz.clique.orth _ _ fun e => r.1.property (Option.some.inj e)) σ B

theorem displayed_sign (hz : Box F Z) (hm : ∀ a l, M a l ∈ unitary (Square s))
    (h : Display (diagram S) F s (plane ∘ Z) T (arrowTable Z M))
    (r : Port I L) (σ : Bool) (j : K) (he : (diagram S).requirePort r (!σ) j) :
    (Z (some r.1.val.2))ᴴ * T j =
      Reader.flip σ (M r.1 r.2) * ((Z (some r.1.val.1))ᴴ * T j) := by
  exact (read_sign hz hm r σ (T j)).mp (h.port _ _ _ he)

end BoundaryDomains.Bounds.Panels
