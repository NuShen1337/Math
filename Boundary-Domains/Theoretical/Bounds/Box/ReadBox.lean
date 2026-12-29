import Theoretical.Bounds.Box.RebaseBox
import Theoretical.Bounds.Box.MapCoordinates
import Theoretical.Bounds.Calibration.UniqueReading
import Theoretical.Bounds.Incidence.StarRecovery

/-! # Extracting one field tuple after a fixed amplification -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

variable [Fintype J] {S : ProductList L J} {P : Table (Option (Option J)) d}
  {T : Table (Check S) d} {U : Table (Port (Option J) L) d}

theorem display_tuple [Nontrivial J] (h : Display (layout S) F s P T U)
    (hb : ∀ i, ∃ A : Block ℂ d s, Entries F A ∧ Aᴴ*A=1 ∧ plane A=P i) :
    ∃ (Z : Option (Option J) → Block ℂ d s) (X : Table L s),
      Box F Z ∧ Action F S X ∧ ∀ j, T j =
        flat (lengthOf (rules S) j) (pack Z (shape (rules S) (uniform (Option J) X) j)) := by
  obtain ⟨Z,hz,rfl,hv⟩ := choose_origin h hb
  obtain ⟨M,hf,hm,hU,he⟩ := choose_meters (S := rules S) hz h
  have hu (j) : M (arc (origin_ne j)) S.id = 1 := (he _ _).trans (hv j)
  subst U
  have hh : Display (diagram (rules S)) F s (plane ∘ Z) T (arrowTable Z M) := h
  obtain ⟨X,hx,hm'⟩ := one_tuple (read_extra hz hm hh) hu hf hm
  refine ⟨Z,X,hz,hx,fun j => ?_⟩
  rw [← hm']
  exact read_test hz hm hh j

theorem repeated_tuple [Nontrivial J] (h : Display (layout S) F s P T U) :
    ∃ (Z : Option (Option J) → Block ℂ (d*Factor.copies F) (s*Factor.copies F))
      (X : Table L (s*Factor.copies F)), Box F Z ∧ Action F S X ∧
      ∀ j, amplify (Factor.copies F) (T j) =
        flat (lengthOf (rules S) j) (pack Z (shape (rules S) (uniform (Option J) X) j)) := by
  exact display_tuple (display_repeat h (Factor.copies F)) fun i =>
    Compiler.basis_at_rank (h.axes.proj i) (h.field i) (h.size i)

end BoundaryDomains.Bounds.Panels
