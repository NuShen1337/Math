import Theoretical.Bounds.Incidence.StarOrbit

/-! # Recovering the complete matrix on each oriented port -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

variable [Fintype I] {S : Script I L K} {Z : Option I → Block ℂ d s}
  {T : Table K d} {U : Table (Port I L) d}

theorem choose_meters (hz : Box F Z) (h : Display (diagram S) F s (plane ∘ Z) T U) :
    ∃ M : Meters I L s, (∀ a l, Entries F (M a l)) ∧
      (∀ a l, M a l ∈ unitary (Square s)) ∧ U = arrowTable Z M ∧
      ∀ a l, M a l = localMap (Z (some a.val.1)) (Z (some a.val.2)) (U (a,l)) := by
  refine ⟨fun a l => localMap (Z (some a.val.1)) (Z (some a.val.2)) (U (a,l)),
    fun a l => ?_,fun a l => ?_,?_,fun _ _ => rfl⟩
  · exact ((hz.field _).star.mul (h.coeff (a,l))).mul (hz.field _)
  · exact local_unit (hz.iso _) (hz.iso _) (h.arrows (a,l))
  · funext r
    exact (recover_map (A := Z (some r.1.val.1)) (B := Z (some r.1.val.2)) (h.arrows r)).symm

end BoundaryDomains.Bounds.Panels
