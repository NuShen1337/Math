import Statement.Bounds.Spectra.LossData

/-! # Exact first and second marginals of a uniform choice of representatives -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Filter Topology Matrix Plateau
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {E : V → V → Prop}
  {d n k l : ℕ} {z t s b : ℝ} {P : Table V d} {Q : Table V n}

variable [NeZero k]

theorem marginal (v : V) (g : Fin k → ℝ) :
    (k:ℝ) * ∑ f : V → Fin k, g (f v) =
      (Fintype.card (V → Fin k):ℝ) * ∑ i, g i := by
  have ht (a : Fin k) : ∑ f : V → Fin k, g (f v+a) = ∑ f : V → Fin k, g (f v) :=
    Equiv.sum_comp (Equiv.addRight (fun _ : V => a)) (fun f => g (f v))
  calc
    _ = ∑ a : Fin k, ∑ f : V → Fin k, g (f v+a) := by simp only [ht,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ = ∑ _f : V → Fin k, ∑ i, g i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => Equiv.sum_comp (Equiv.addLeft (f v)) g
    _ = _ := by simp

theorem joint_marginal {u v : V} (hu : u ≠ v) (g : Fin k → Fin k → ℝ) :
    (k:ℝ)^2 * ∑ f : V → Fin k, g (f u) (f v) =
      (Fintype.card (V → Fin k):ℝ) * ∑ i, ∑ j, g i j := by
  have ht (a : Fin k × Fin k) :
      ∑ f : V → Fin k, g (f u+a.1) (f v+a.2) = ∑ f : V → Fin k, g (f u) (f v) := by
    let b (x : V) := if x=u then a.1 else a.2
    have h := Equiv.sum_comp (Equiv.addRight b) (fun f => g (f u) (f v))
    change ∑ f : V → Fin k, g (f u + b u) (f v + b v) = _ at h
    simpa [b,Ne.symm hu] using h
  calc
    _ = ∑ a : Fin k × Fin k, ∑ f : V → Fin k, g (f u+a.1) (f v+a.2) := by
      simp only [ht,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_mul,sq]
    _ = ∑ _f : V → Fin k, ∑ i, ∑ j, g i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Fintype.sum_prod_type]
      simp_rw [show ∀ i, ∑ j, g (f u+i) (f v+j) = ∑ j, g (f u+i) j from
        fun i => Equiv.sum_comp (Equiv.addLeft (f v)) (g (f u+i))]
      exact Equiv.sum_comp (Equiv.addLeft (f u)) (fun i => ∑ j, g i j)
    _ = _ := by simp

end BoundaryDomains.Bounds.Loss
