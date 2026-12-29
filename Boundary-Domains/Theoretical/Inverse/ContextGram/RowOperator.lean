import Theoretical.Inverse.ContextGram.MaximalBlock

/-! # The full operator estimate from off-diagonal block norms -/

noncomputable section
namespace BoundaryDomains.Binary

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {I : Type} [Fintype I] {d m b : ℕ} {F : Coeff} {z : ℝ}

theorem block_bound {P : Table I m} (hc : Clique P) (hs : ∑ i, P i = 1)
    {A : Square m} (ha : A.IsHermitian) (hz : 0 ≤ z)
    (he : ∀ i, P i*A*P i=0) (ht : ∀ i j, i≠j → ‖P i*A*P j‖ ≤ z) :
    ‖A‖ ≤ (Fintype.card I - 1 : ℕ) * z := by
  rcases eq_or_ne m 0 with rfl|hn
  · have h : A=0 := by ext i; exact Fin.elim0 i
    rw [h,norm_zero]
    positivity
  let : NeZero m := ⟨hn⟩
  have h (i : Fin m) : |Ordered.values ha i| ≤ (Fintype.card I - 1 : ℕ) * z := by
    obtain ⟨R,_,hr,hm⟩ := Clock.Curve.projection_at ha i
    exact eigenvalue_bound hc hs hr hm hz he ht
  conv_lhs => rw [Ordered.represent ha]
  exact Forms.resolve_norm ha.eigenvectorUnitary
    (fun i => Ordered.values ha (Ordered.index m i)) (by positivity) fun i => h _

end BoundaryDomains.Binary
