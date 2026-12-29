import Theoretical.Bounds.Volume.VolumeDerivative

/-! # The moving metric dominates its initial value -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

theorem mass_nonneg {B : Table V d} (hp : ∀ i, IsProjection (B i)) : 0 ≤ mass B := by
  apply sum_nonneg
  intro i _
  have he := (posSemidef_conjTranspose_mul_self (B i)).nonneg
  rwa [(hp i).hermitian,(hp i).idem] at he

theorem above_identity (hq : IsPath P Q) (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i))
    (hy : Transport Q X Y) (ht : 0 ≤ T) : 1 ≤ metric (X T) := by
  let g := fun s => X s * mass (Q s) * (X s)ᴴ
  have hd : ∀ s ∈ Set.uIcc (0:ℝ) T, HasDerivAt (fun t => metric (X t)) (g s) s := by
    rw [Set.uIcc_of_le ht]
    exact fun s hs => metric_deriv (hy.advance s hs.1)
      (mass_star fun i => (hp s hs.1 i).hermitian)
  have hc : ContinuousOn g (Set.uIcc (0:ℝ) T) := by
    rw [Set.uIcc_of_le ht]
    have hx : ContinuousOn X (Set.Icc (0:ℝ) T) := fun s hs =>
      (hy.advance s hs.1).continuousAt.continuousWithinAt
    have hm : ContinuousOn (fun s => mass (Q s)) (Set.Icc (0:ℝ) T) := fun s hs =>
      (mass_deriv (hq.2 s hs.1)).continuousAt.continuousWithinAt
    exact (hx.mul hm).mul hx.star
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have he : metric (X 0) = 1 := by simp [metric,hy.start]
  rw [he] at hh
  rw [← sub_nonneg,← hh]
  rw [intervalIntegral.integral_of_le ht]
  apply MeasureTheory.integral_nonneg_of_ae
  exact (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
    ((mass_nonneg (hp s hs.1.le)).posSemidef.mul_mul_conjTranspose_same (X s)).nonneg

end BoundaryDomains.Bounds.Flow
