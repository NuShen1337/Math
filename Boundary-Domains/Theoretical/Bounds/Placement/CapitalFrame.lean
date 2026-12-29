import Theoretical.Bounds.Placement.CongruentPair
import Theoretical.Bounds.Placement.AxisMask
import Theoretical.Bounds.Placement.SevenAxes
import Theoretical.Bounds.Placement.LiftLocal

/-! # A rational rotation placing the first block on a coordinate axis -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem tag_scale [Fintype I] (e : I × Fin s ≃ Fin d) (a : I) (r : ℕ) (F : Coeff) :
    Entries F ((r : ℂ) • tag e a) := by
  exact ((tag_box e F).field a).smul (by simpa using F.rational_scalar (r : ℚ))

theorem rational_frame [Fintype J] {S : ProductList L J} {X : Table L s}
    (e : Stage J × Fin s ≃ Fin d) (a : Stage J) (ht : Fintype.card J = r^2)
    (hx : Action .rational S X) :
    ∃ Z : Stage J → Block ℂ d s, Box .rational Z ∧ leftCol S Z X = (r : ℂ) • tag e a := by
  have hz := tag_box e .rational
  have hg := (pair_grams hz hx).1
  rw [ht] at hg
  obtain ⟨U,fu,hu⟩ := Alignment.align (F := .rational) (A := leftCol S (tag e) X)
    (B := (r:ℂ) • tag e a) (written_entries hz hx).1 (tag_scale e a r _)
    (hg.trans (scaled_gram (hz.iso a) r).symm)
  refine ⟨_,change_frame hz U fu,?_⟩
  rw [leftCol,change_column]
  exact hu

theorem rational_box [Fintype I] {Z : I → Block ℂ d s} (hz : Box .rational Z) (F : Coeff) :
    Box F Z := by
  exact ⟨fun i => rational_entries (hz.field i) F,hz.gram,hz.order⟩

theorem rational_action {S : ProductList L J} {X : Table L s} (hx : Action .rational S X)
    (F : Coeff) : Action F S X := by
  exact ⟨fun i => rational_entries (hx.field i) F,hx.basis,hx.unit,hx.product⟩

end BoundaryDomains.Bounds.Capacity
