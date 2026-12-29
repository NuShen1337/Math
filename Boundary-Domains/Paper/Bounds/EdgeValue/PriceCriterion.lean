import Paper.Bounds.EdgeValue.DiminishingCost
import Paper.Bounds.EdgeValue.EdgePrice

/-! # Equality of the endpoints from bounded-price sequences -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem price_criterion [Fintype V] [Nonempty V] (hL : ∀ i, ¬G i i)
    (hp : p.Prime) (S : Schedule F G p) :
    strict F G = soft .complex G ↔ ∀ b k, Included S b k → BoundedApproach S b k := by
  have ho := (strict_le_complex F G).trans (strict_le_soft _ _)
  constructor
  · intro he b k h
    apply (bounded_approach_iff S hp h.1 h.2.1).mpr
    rw [he]
    exact (S.included_iff hp h.1 h.2.1).mp h
  · intro h
    by_contra he
    obtain ⟨b,k,hb,hk,ha,hc⟩ := positive_ratio (Spectral.strict_pos F hL).le (lt_of_le_of_ne ho he)
    have hh := h b k ((S.included_iff hp hb hk).mpr hc.le)
    exact ha.not_ge ((bounded_approach_iff S hp hb hk).mp hh)

end BoundaryDomains.Bounds.Capacity
