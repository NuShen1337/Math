import Theoretical.Bounds.Weights.GramLower

/-! # Positive semidefinite weights on the outer graph -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {K : Type} [RCLike K] {k m r : ℕ} {B : Block ℝ k k} {d : ℝ}

/-- A positive semidefinite weight matrix with constant row sum dominates
the constant kernel d/k. No pointwise bound on an untested pair is needed. -/
theorem weight_scalar (hk : 0 < k) (hb : B.PosSemidef) (hd : ∀ i, ∑ j, B i j = d)
    (x : Fin k → ℝ) :
    d * (∑ i, x i)^2 ≤ (k:ℝ)*∑ i, ∑ j, B i j * (x i * x j) := by
  let u : Fin k → ℝ := fun _ => 1
  let s := ∑ i, x i
  have hu : B *ᵥ u = d • u := by
    ext i
    simp [Matrix.mulVec,dotProduct,u,hd]
  have hx : x ⬝ᵥ (B *ᵥ u) = d*s := by
    rw [hu,dotProduct_smul]
    simp [dotProduct,u,s]
  have hu' : u ⬝ᵥ (B *ᵥ x) = d*s := by
    have he := hb.isHermitian.star_dotProduct_mulVec_comm x u
    simpa only [star_trivial,hx] using he.symm
  have h₁ : u ⬝ᵥ (B *ᵥ u) = d*k := by
    rw [hu,dotProduct_smul]
    simp [dotProduct,u]
  have h₂ : x ⬝ᵥ (B *ᵥ x) = ∑ i, ∑ j, B i j * (x i * x j) := by
    simp only [dotProduct, Matrix.mulVec,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h := hb.dotProduct_mulVec_nonneg ((k:ℝ) • x - s • u)
  simp only [star_trivial,Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
    dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,hu',hx,h₁,h₂] at h
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by positivity)
  unfold s at h
  linarith

theorem weight_pair (hk : 0 < k) (hb : B.PosSemidef) (hd : ∀ i, ∑ j, B i j = d)
    (Q : Fin k → Block K m m) :
    d * energy (∑ i, Q i) ≤ (k:ℝ) * ∑ i, ∑ j, B i j * pair (Q i) (Q j) := by
  let a := fun p : Fin m × Fin m => fun i => RCLike.re (Q i p.2 p.1)
  let b := fun p : Fin m × Fin m => fun i => RCLike.im (Q i p.2 p.1)
  have he : energy (∑ i, Q i) = ∑ p, ((∑ i, a p i)^2 + (∑ i, b p i)^2) := by
    simp only [a,b,energy_entries,Fintype.sum_prod_type,Matrix.sum_apply,RCLike.norm_sq_eq_def,
      map_sum,← sq]
  have hp (i j : Fin k) :
      pair (Q i) (Q j) = ∑ p, (a p i * a p j + b p i * b p j) := by
    simp [pair,a,b,Fintype.sum_prod_type,Matrix.trace,Matrix.mul_apply,RCLike.mul_re]
  rw [he,Finset.mul_sum]
  have hc (p : Fin m × Fin m) :
      d*((∑ i, a p i)^2 + (∑ i, b p i)^2) ≤
        (k:ℝ)*∑ i, ∑ j, B i j * (a p i*a p j + b p i*b p j) := by
    simpa only [mul_add,Finset.sum_add_distrib] using
      add_le_add (weight_scalar hk hb hd (a p)) (weight_scalar hk hb hd (b p))
  refine (Finset.sum_le_sum (fun p _ => hc p)).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [hp,Finset.mul_sum]

/-- The moment step for an arbitrary nonnegative total allowance L. -/
theorem weighted_moment (hk : 0 < k) (hr : 0 < r) (hb : B.PosSemidef)
    (hd : ∀ i, ∑ j, B i j = d) (Q : Fin k → Block K m m)
    (hq : ∀ i, IsProjection (Q i)) (hrk : ∀ i, (Q i).rank = r)
    {L : ℝ} (hL : 0 < L) (hd' : 0 ≤ d)
    (h : ∑ i, ∑ j, B i j * pair (Q i) (Q j) ≤ (r:ℝ)*L) :
    (r:ℝ)*k*d/L ≤ m := by
  have hm : 0 < m := hr.trans_le ((hrk ⟨0,hk⟩).symm.le.trans
    ((rank_le_card_height _).trans (Fintype.card_fin m).le))
  have ht (i : Fin k) : pair 1 (Q i) = r := by
    rw [pair,conjTranspose_one,Matrix.one_mul,(hq i).trace_eq_rank,hrk]
    simp
  have he := trace_square_le (∑ i, Q i) hm
  rw [pair_comm,pair_sum] at he
  simp only [ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have hs := (weight_pair hk hb hd Q).trans
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k))
  rw [div_le_iff₀ hL]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)*r)
  linarith [mul_le_mul_of_nonneg_left he hd',
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m)]

end BoundaryDomains.Bounds
