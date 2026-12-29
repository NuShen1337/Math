import Theoretical.Bounds.Placement.ChangeFrame
import Theoretical.Bounds.Placement.ShiftColumns
import Theoretical.Bounds.Box.StandardBox

/-! # Joint realization with two prescribed columns over the same field -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem match_columns [Fintype J] {S : ProductList L J} {Z : Stage J → Block ℂ d s}
    {X : Table L s} (hz : Box F Z) (hx : Action F S X) (fa : Entries F A) (fb : Entries F B)
    (ha : Aᴴ*A=(Fintype.card J:ℂ) • (1 : Square s))
    (hb : Bᴴ*B=((Fintype.card J+1:ℕ):ℂ) • (1 : Square s)) (he : Aᴴ*B=bill S X) :
    ∃ W : Stage J → Block ℂ d s, Box F W ∧ leftCol S W X = A ∧ rightCol S W X = B := by
  obtain ⟨hf,hg⟩ := written_entries hz hx
  obtain ⟨h₁,h₂,h₃⟩ := pair_grams hz hx
  obtain ⟨U,fu,hu,hv⟩ := columns_align hf hg fa fb (h₁.trans ha.symm) (h₂.trans hb.symm)
    (h₃.trans he.symm)
  refine ⟨_,change_frame hz U fu,?_,?_⟩
  · rw [leftCol,change_column];exact hu
  · rw [rightCol,change_column];exact hv

end BoundaryDomains.Bounds.Capacity
