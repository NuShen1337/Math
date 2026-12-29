import Theoretical.Bounds.EdgeCapacity.CompressionRank
import Theoretical.Bounds.EdgeCapacity.CompressionGram
import Theoretical.Bounds.EdgeCapacity.RepeatedValue
import Theoretical.Bounds.Calibration.CalibrationWrite

/-! # Rank and trace identities at the physical order of the graph -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem compression_cost (ht : 0 < t) (hk : 0 < k) (hd : d = (t+2)*s)
    (ha : Aᴴ*A = (t : ℂ) • (1 : Square s)) (he : Aᴴ*B = (16 : ℂ) • M) :
    rankValue (compress t k (flat t A) (flat (t+1) B)) = rankValue M / (t+2 : ℝ) ∧
    mass (compress t k (flat t A) (flat (t+1) B)) = hsSquare M / ((t+2 : ℝ)*k^2) := by
  rw [compression_gram ht hk he]
  constructor
  · rw [rankValue,rankValue,restrict_rank ht ha,normalized_rank hk,hd]
    push_cast
    simp only [div_eq_mul_inv,mul_inv]
    ring
  · rw [mass,restrict_trace ht ha,normalized_trace,hsSquare,hd]
    push_cast
    simp only [div_eq_mul_inv,mul_inv]
    ring

theorem pair_cost [Fintype J] {S : ProductList L J} {Z : Stage J → Block ℂ d s}
    {X : Table L s} (hz : Box F Z) (hx : Action F S X) (he : bill S X = (16 : ℂ) • M)
    (ht : Fintype.card J = t) (hk : 0 < k) :
    let P := flat t (leftCol S Z X)
    let Q := flat (t+1) (rightCol S Z X)
    rankValue (compress t k P Q) = rankValue M / (t+2 : ℝ) ∧
      mass (compress t k P Q) = hsSquare M / ((t+2 : ℝ)*k^2) := by
  subst t
  exact compression_cost (Fintype.card_pos_iff.mpr ⟨S.pivot⟩) hk (stage_order hz)
    (pair_grams hz hx).1 ((column_pair hz hx).trans he)

end BoundaryDomains.Bounds.Capacity
