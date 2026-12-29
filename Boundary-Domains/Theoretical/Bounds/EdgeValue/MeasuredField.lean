import Statement.Bounds.EdgeValue.PriceData
import Theoretical.Bounds.EdgeValue.PositiveCorner
import Theoretical.Bounds.EdgeValue.CoordinateTail

/-! # A reading retains the physical configuration and its field conditions -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

variable [Fintype V] {T : Table (Board G b k n) d}

theorem Valid.measured (ht : Valid F G b k n t p T) :
    Measured F G b k n t p (reading G b k n t T) := by
  exact ⟨ht.1,ht.2.1,T,ht.2.2.1,ht.2.2.2.1,ht.2.2.2.2,rfl⟩

theorem Measured.lift (ht : Measured F G b k n t p P) :
    ∃ T : Table (Board G b k n) d, Valid F G b k n t p T ∧ reading G b k n t T = P := by
  obtain ⟨hd,hl,T,hu,hv,hr,rfl⟩ := ht
  exact ⟨T,⟨hd,hl,hu,hv,hr⟩,rfl⟩

theorem natural_priced (F : Coeff) (G : V → V → Prop) (b k n t p : ℕ) :
    Priced F G b k n t p (naturalFee G b k n t p) := by
  exact fun _ _ _ => ⟨le_rfl,coordinate_free p⟩

end BoundaryDomains.Bounds.Capacity
