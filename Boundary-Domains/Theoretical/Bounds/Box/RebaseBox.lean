import Theoretical.Bounds.Box.BoxCover
import Theoretical.Bounds.Calibration.CommonOrigin

/-! # Coordinatizing each output by its reference map from the input -/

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

theorem choose_origin (h : Display (layout S) F s P T U)
    (hb : ∀ i, ∃ A : Block ℂ d s, Entries F A ∧ Aᴴ*A=1 ∧ plane A=P i) :
    ∃ Z : Option (Option J) → Block ℂ d s, Box F Z ∧ P=plane ∘ Z ∧
      ∀ j, localMap (Z (some none)) (Z (some (some j))) (U (arc (origin_ne j),S.id)) = 1 := by
  obtain ⟨A,fa,ha,he⟩ := hb (some none)
  obtain ⟨B,fb,hb,hb'⟩ := hb none
  let V := fun j => U (arc (origin_ne j),S.id)
  let Z : Option (Option J) → Block ℂ d s
    | none => B
    | some none => A
    | some (some j) => V j * A
  have hv (j) : (V j * A)ᴴ * (V j * A) = 1 ∧ plane (V j * A) = P (some (some j)) :=
    next_axis (h.arrows (arc (origin_ne j),S.id)) ha he
  have hz (i) : plane (Z i) = P i := by
    rcases i with _|(_|j)
    · exact hb'
    · exact he
    · exact (hv j).2
  refine ⟨Z,box_of_axes h.axes ?_ ?_ ?_ hz,funext fun i => (hz i).symm,?_⟩
  · rw [Fintype.card_option]
    exact order_size h
  · rintro (_|(_|j))
    · exact fb
    · exact fa
    · exact (h.coeff _).mul fa
  · rintro (_|(_|j))
    · exact hb
    · exact ha
    · exact (hv j).1
  · intro j
    rw [localMap,Matrix.mul_assoc]
    exact (hv j).1

end BoundaryDomains.Bounds.Panels
