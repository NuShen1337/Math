import Theoretical.Bounds.EdgeValue.LocalHeight

/-! # A nonzero positive compression and the rank versus trace inequality -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

theorem positive_mass (ht : P.PosSemidef) (hr : 0 < rankValue P) :
    0 < mass P := by
  have hd : d ≠ 0 := by
    intro he
    simp [rankValue,he] at hr
  have hn : P.rank ≠ 0 := by
    intro he
    simp [rankValue,he] at hr
  have hu : (univ.filter fun i => ht.isHermitian.eigenvalues i ≠ 0).Nonempty := by
    rw [← card_pos,← support_size]
    exact Nat.pos_of_ne_zero hn
  rw [mass,← supported_trace ht.isHermitian]
  exact div_pos (sum_pos (positive_eigenvalue ht) hu) (by positivity)

theorem compression_log (ht : P.PosSemidef) (hl : localized p P) (hp : p.Prime)
    (hr : 0 < rankValue P) :
    rankValue P * Real.log (rankValue P / mass P) ≤ -Real.log (tailValue P).re / d ∧
      -Real.log (tailValue P).re / d ≤ determinantFee p P := by
  obtain ⟨_,_,_,_,he⟩ := local_amount hp hl (tail_positive ht)
  exact ⟨invoice_log (positive_mass ht hr) hr (normalized_exponential _ ht),he⟩

end BoundaryDomains.Bounds.Capacity
