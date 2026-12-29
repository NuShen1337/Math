import Theoretical.Foundations.Tables.Compactness
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Finite real-linear transports of projection tables -/

noncomputable section
namespace BoundaryDomains

open scoped Matrix Matrix.Norms.L2Operator
open Matrix

variable {d m : ℕ} {V : Type*}

/-- The C*-identity forces a multiplicative real-linear star map to be
contractive. This version also covers complex-to-real block encoding. -/
theorem contractive (L : Square d →ₗ[ℝ] Square m)
    (hm : ∀ A B, L (A * B) = L A * L B) (hs : ∀ A, L Aᴴ = (L A)ᴴ)
    (X : Square d) : ‖L X‖ ≤ ‖X‖ := by
  let T := LinearMap.toContinuousLinearMap L
  have bound : ‖T‖ ≤ Real.sqrt ‖T‖ := by
    refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun A => ?_
    have h := T.le_opNorm (Aᴴ * A)
    change ‖L (Aᴴ * A)‖ ≤ ‖T‖ * ‖Aᴴ * A‖ at h
    rw [hm, hs, l2_opNorm_conjTranspose_mul_self,
      l2_opNorm_conjTranspose_mul_self] at h
    change ‖L A‖ ≤ _
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _), sq, sq]
    exact h
  have u : ‖T‖ ≤ 1 := by
    have hsq := Real.sq_sqrt (norm_nonneg T)
    nlinarith [sq_le_sq' ((neg_nonpos.mpr (Real.sqrt_nonneg ‖T‖)).trans
      (norm_nonneg T)) bound]
  exact (T.le_opNorm X).trans ((mul_le_mul_of_nonneg_right u (norm_nonneg _)).trans_eq (one_mul _))

theorem reindex_trace {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (A : Matrix ι ι ℂ) : (reindex e e A).trace = A.trace :=
  e.symm.sum_comp fun i => A i i

theorem map_projection (L : Square d →ₗ[ℝ] Square m)
    (hm : ∀ A B, L (A * B) = L A * L B) (hs : ∀ A, L Aᴴ = (L A)ᴴ)
    {P : Square d} (hp : IsProjection P) : IsProjection (L P) :=
  ⟨by rw [← hs, hp.hermitian], by rw [← hm, hp.idem]⟩

theorem transport_fits {F H : Coeff} {E : V → V → Prop} {z : ℝ} {P : Table V d}
    (L : Square d →ₗ[ℝ] Square m)
    (hm : ∀ A B, L (A * B) = L A * L B) (hs : ∀ A, L Aᴴ = (L A)ᴴ)
    (hc : ∀ X : Square d, (∀ i j, F.admits (X i j)) → ∀ i j, H.admits (L X i j))
    (hp : Fits F E z P) : Fits H E z (fun v => L (P v)) where
  proj v := map_projection L hm hs (hp.proj v)
  coeff v := hc _ (hp.coeff v)
  edge u v e := by
    rw [← hm]
    exact (contractive L hm hs _).trans (hp.edge u v e)

theorem scaled_score [Fintype V] {k : ℕ} (hk : 0 < k)
    (P : Table V d) (Q : Table V m) (hm : m = d*k)
    (hr : ∀ v, (Q v).rank = (P v).rank*k) : score Q = score P := by
  have h : totalRank Q = totalRank P * k := by
    simp only [totalRank, hr, Finset.sum_mul]
  rw [score, score, h, hm, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (by positivity)

end BoundaryDomains
