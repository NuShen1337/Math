import Theoretical.Bounds.SchurResidual.GramEstimate

/-! # Input bits for the edge verifier in the matrix order and threshold data -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix FiniteTest Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {d b p q n : ℕ} {U V : IntBlock d}

theorem edge_bits (p q : ℕ)
    (hu : ∀ i j, |(U i j).re| ≤ (b:ℤ) ∧ |(U i j).im| ≤ (b:ℤ))
    (hv : ∀ i j, |(V i j).re| ≤ (b:ℤ) ∧ |(V i j).im| ≤ (b:ℤ)) :
    inputBits (present (FiniteTest.residual ((q:GaussianInt) • (U*V)) (p*b*b))) ≤
      residualBits d (scaleBits b p q) := by
  obtain ⟨hb,hp,hq⟩ := scale_input b p q
  exact present_bound (residual_entry _ (scalar_product_bound hb hp) (scaled_product hb hq hu hv))

theorem state_mono {L K : ℕ} (h : L ≤ K) :
    stateBits d L ≤ stateBits d K := by
  unfold stateBits minorExp entryExp clearExp
  gcongr

theorem work_mono {L K : ℕ} (h : L ≤ K) :
    workBits d L ≤ workBits d K := by
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (state_mono h)) _

end BoundaryDomains.Bounds.Schur
