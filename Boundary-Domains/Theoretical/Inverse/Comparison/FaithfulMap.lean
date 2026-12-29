import Theoretical.Inverse.Comparison.SupportLower

/-! # Zero trace gives zero support in any finite amplification -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} [Fintype J]

theorem matrix_faithful (ht : Tracial.FiniteFactor τ) {P : Matrix J J R}
    (hp : Proj P) (he : mtrace τ P = 0) : P = 0 := by
  have hu : (∑ i, ∑ j, Tracial.squareTwo τ (P j i)) = 0 := by
    have hv : mtrace τ (Pᴴ * P) = 0 := by rw [hp.1,hp.2,he]
    simp only [mtrace,Matrix.mul_apply,tau_sum ht,Complex.re_sum,conjTranspose_apply] at hv
    exact hv
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg
    (fun j _ => ht.nonneg (P j i)))).mp hu
  ext i j
  exact (ht.faithful _).mp ((sum_eq_zero_iff_of_nonneg (fun i _ => ht.nonneg (P i j))).mp
    (hz j (mem_univ j)) i (mem_univ i))

theorem zero_image [Fintype I] (ht : Tracial.FiniteFactor τ) (hc : Comparable τ)
    (hs : SupportCuts τ) {D : Tower} {φ : R →+* D.Space} (hφ : PreservesStar φ)
    {X : Matrix I J R} (hx : X.map φ = 0) : X = 0 := by
  obtain ⟨P,hp,he⟩ := rank_from_cuts ht hc hs hφ X
  rw [hx,rk_zero] at he
  have hz := matrix_faithful ht hp.1 he.symm
  simpa only [hz,Matrix.mul_zero] using hp.2.1.symm

end BoundaryDomains.RankRing
