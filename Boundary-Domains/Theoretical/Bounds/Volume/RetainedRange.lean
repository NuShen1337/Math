import Theoretical.Bounds.Volume.LeakDerivative

/-! # The transported columns stay in the evolving range -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

theorem leak_zero (h₀ : ∀ i, IsProjection (P i)) (hq : IsPath P Q)
    (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i)) (hy : Transport Q X Y)
    (i : V) (ht : 0 ≤ t) : (1-Q t i)*Y t*P i = 0 := by
  let g := fun s => (1-Q s i)*Y s*P i
  let A := fun s => (Q s i - (1/2:ℝ) • (1 : Square d))*mass (Q s)
  have hg (s) (hs : 0 ≤ s) : HasDerivAt g (A s * g s) s := leak_deriv hq hy i hs
  have hc : ContinuousOn g (Set.Icc 0 t) := fun s hs =>
    (hg s hs.1).continuousAt.continuousWithinAt
  have h0 : g 0 = 0 := by
    unfold g
    rw [hq.1,hy.startInv,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,(h₀ i).idem,sub_self]
  have hb (s) (hs : s ∈ Set.Ico 0 t) :
      ‖A s * g s‖ ≤ 2*(Fintype.card V:ℝ) * ‖g s‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (leak_bound (hp s hs.1) i)
      (norm_nonneg _))
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hc
    (fun s hs => (hg s hs.1).hasDerivWithinAt) h0 hb t ⟨ht,le_rfl⟩

theorem retains (h₀ : ∀ i, IsProjection (P i)) (hq : IsPath P Q)
    (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i)) (hy : Transport Q X Y)
    (i : V) (ht : 0 ≤ t) (hb : Bᴴ*B = 1) (he : B*Bᴴ = P i) :
    Q t i * (Y t * B) = Y t * B := by
  have hfix : P i * B = B := by rw [← he,Matrix.mul_assoc,hb,Matrix.mul_one]
  have hh := congrArg (fun M : Square d => M * B) (leak_zero h₀ hq hp hy i ht)
  rw [Matrix.mul_assoc _ (P i),hfix,Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,
    Matrix.zero_mul,sub_eq_zero] at hh
  exact hh.symm

end BoundaryDomains.Bounds.Flow
