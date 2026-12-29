import Theoretical.Bounds.Incidence.StarProjection

/-! # Realizing every test at once inside a fixed orthogonal frame -/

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

theorem write_shape (hz : Box F Z) (hm : ∀ a l, M a l ∈ unitary (Square s))
    (hf : ∀ a l, Entries F (M a l)) (he : obeys S M) :
    Display (diagram S) F s (plane ∘ Z)
      (fun j => flat (lengthOf S j) (pack Z (shape S M j))) (arrowTable Z M) := by
  have hp j := flat_proj (active_count S j) (column_gram hz hm S j)
  refine ⟨hz.clique,hz.cover,hz.space_entries,hz.size,hp,fun j =>
    flat_field (hz.stack_entries (shape_field hf j)) _,fun j =>
      flat_rank (active_count S j) (column_gram hz hm S j),?_,arrow_axis hz hm,?_,?_,
        write_port hz hm he⟩
  · intro j
    apply zero_rev (hz.clique.proj _) (hp j)
    rw [flat_annihilate (active_count S j) (column_gram hz hm S j),Function.comp_apply,
      zero_row (hz.iso _),hz.coord]
    rfl
  · intro r
    exact ((hz.field _).mul (hf _ _)).mul (hz.field _).star
  · intro i j hb
    rw [flat_annihilate (active_count S j) (column_gram hz hm S j),Function.comp_apply,
      zero_row (hz.iso _),hz.coord]
    exact shape_blank hb.1 hb.2

end BoundaryDomains.Bounds.Panels
