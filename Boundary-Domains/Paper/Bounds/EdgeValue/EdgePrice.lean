import Paper.Bounds.EdgeValue.CapacityPrice
import Paper.Bounds.Spectra.FixedMass

/-! # Recovering the exact gap by pricing the missing edge -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem edge_price [Fintype V] [Nonempty V] (hL : ∀ i, ¬G i i)
    (hp : p.Prime) (S : Schedule F G p) :
    soft .complex G - strict F G = sSup (gains S) := by
  symm
  apply target_sup (Spectral.strict_pos F hL) ((strict_le_complex F G).trans (strict_le_soft _ _))
  · rintro _ ⟨b,k,hb,rfl⟩
    exact ⟨_,(S.included_iff hp hb.1 hb.2.1).mp hb,S.term hp hb.1 hb.2.1⟩
  · intro b k hb hk hK
    exact ⟨b,k,(S.included_iff hp hb hk).mpr hK,(S.term hp hb hk).symm⟩

end BoundaryDomains.Bounds.Capacity
