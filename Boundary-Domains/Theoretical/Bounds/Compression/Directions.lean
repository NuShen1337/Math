import Theoretical.Bounds.Compression.FreeSpace

/-! # A finite family of shared perturbations

The matrix units give the covariance identity exactly. Every vertex uses
the same unit in a given perturbation.
-/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {m d a b : ℕ}

theorem seed_sum (A : Block K m m) (d : ℕ) :
    (∑ i : Fin m × Fin d, (seed i)ᴴ * A * seed i) =
      A.trace • (1 : Block K d d) := by
  rw [Fintype.sum_prod_type]
  simp only [seed,conjTranspose_single,star_one, single_mul_mul_single,one_mul,mul_one]
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.sum_apply, single, Matrix.trace]
  · have hn (l : Fin d) : ¬ (l = i ∧ l = j) := fun f => h (f.1.symm.trans f.2)
    simp [Matrix.sum_apply, single, Matrix.one_apply_ne h,hn]

theorem direction_orthogonal {P : Block K m m} {Y : Block K m b}
    (h : Yᴴ * P = 0) (X : Block K d a) (i : Fin m × Fin d) :
    Yᴴ * direction P X i = 0 := by
  simp only [direction,Matrix.mul_smul,← Matrix.mul_assoc,h, Matrix.zero_mul,smul_zero]

theorem direction_cross {P Q : Block K m m} (hp : IsProjection P) (hq : IsProjection Q)
    (X : Block K d a) (Y : Block K d b) :
    ∑ i, (direction P X i)ᴴ * direction Q Y i = beta P Q • (Xᴴ * Y) := by
  have he (i : Fin m × Fin d) :
      (P * seed i * X)ᴴ * (Q * seed i * Y) = Xᴴ * ((seed i)ᴴ * (P*Q) * seed i) * Y := by
    simp only [conjTranspose_mul,hp.hermitian,Matrix.mul_assoc]
  simp only [direction,conjTranspose_smul,star_trivial,Matrix.smul_mul, Matrix.mul_smul,he,
    ← Finset.smul_sum,← Matrix.sum_mul,← Matrix.mul_sum,seed_sum]
  rw [trace_overlap hp hq,Matrix.mul_one]
  have hr (c : ℝ) (M : Block K a b) : (c : K) • M = c • M := by
    ext i j
    simp [RCLike.real_smul_eq_coe_mul]
  rw [hr,smul_smul,smul_smul]
  congr 1
  simp only [beta,div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem direction_self {P : Block K m m} (hp : IsProjection P) (hk : 0 < P.rank)
    {X : Block K d a} (hx : Xᴴ * X = 1) :
    ∑ i, (direction P X i)ᴴ * direction P X i = 1 := by
  have he : pair P P = P.rank := projection_energy hp
  rw [direction_cross hp hp, hx,beta,he,Real.mul_self_sqrt (by positivity),
      div_self (by positivity),one_smul]

theorem change_sum {P Q : Block K m m} (hp : IsProjection P) (hq : IsProjection Q)
    (hk : 0 < P.rank) (hl : 0 < Q.rank) {X : Block K d a} {Y : Block K d b}
    (hx : Xᴴ * X = 1) (hy : Yᴴ * Y = 1) (N : Block K a b) :
    ∑ i, changeBlock N (direction P X i) (direction Q Y i) =
      (4 : ℝ) • (beta P Q • (Xᴴ * Y) - N) := by
  simp only [changeBlock,Finset.sum_sub_distrib,← Finset.smul_sum,
    ← Matrix.sum_mul, ← Matrix.mul_sum,direction_self hp hk hx,direction_self hq hl hy,
    direction_cross hp hq,Matrix.one_mul,Matrix.mul_one]
  rw [smul_sub, sub_sub, ← add_smul]
  norm_num

end BoundaryDomains.Bounds
