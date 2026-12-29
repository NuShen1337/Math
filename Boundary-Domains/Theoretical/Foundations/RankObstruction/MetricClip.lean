import Theoretical.Foundations.HermitianForms.DiagonalMetric

/-! # Rank excision of ill-conditioned directions in an invariant form -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

theorem clip_interval {r x : ℝ} (hr : 1 < r) (hx : 0 < x)
    (h : r^2*distortion x ≤ 1) : x ≤ (r+1)/(r-1) ∧ x⁻¹ ≤ (r+1)/(r-1) := by
  have h1 : 0 < 1+x := by linarith
  have h2 : 0 < r-1 := by linarith
  have h3 : -1 ≤ r*((x-1)/(1+x)) ∧ r*((x-1)/(1+x)) ≤ 1 := by
    have he : (r*((x-1)/(1+x)))^2 ≤ 1 := by rw [mul_pow]; exact h
    constructor <;> nlinarith
  rw [← mul_div_assoc] at h3
  have h4 := (le_div_iff₀ h1).mp h3.1
  have h5 := (div_le_iff₀ h1).mp h3.2
  rw [le_div_iff₀ h2,le_div_iff₀ h2,inv_mul_le_iff₀ hx]
  constructor <;> linarith

theorem clip_rank (U : Frame d) (r : ℝ) (a x : Fin d → ℝ) :
    ((resolve U x - resolve U (fun k => clipped r (a k) (x k))).rank : ℝ) ≤
      r^2 * ∑ k, distortion (a k) := by
  classical
  rw [resolve_sub,resolve_rank,← Finset.sum_boole,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  split
  next h =>
    have he : ¬ r^2 * distortion (a k) ≤ 1 := by
      intro hh
      simp [clipped,hh] at h
    exact (lt_of_not_ge he).le
  next => exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem clip_norm [NeZero d] (U : Frame d) {r : ℝ} (hr : 1 < r)
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    ‖resolve U (fun k => clipped r (a k) (Real.sqrt (a k)))‖ ≤ Real.sqrt ((r+1)/(r-1)) ∧
    ‖resolve U (fun k => clipped r (a k) (Real.sqrt (a k))⁻¹)‖ ≤ Real.sqrt ((r+1)/(r-1)) := by
  constructor
  · refine resolve_norm _ _ (Real.sqrt_nonneg _) fun k => ?_
    unfold clipped
    split
    next h =>
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (clip_interval hr (ha k) h).1
    next => simp
  · refine resolve_norm _ _ (Real.sqrt_nonneg _) fun k => ?_
    unfold clipped
    split
    next h =>
      rw [← Real.sqrt_inv,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (clip_interval hr (ha k) h).2
    next => simp

theorem rank_three (P Q P' Q' W : Sq d) :
    (P*W*Q-P'*W*Q').rank ≤ (P-P').rank + (Q-Q').rank := by
  refine (RankCost.triangle _ (P'*W*Q) _).trans (Nat.add_le_add ?_ ?_)
  · rw [← sub_mul,← sub_mul]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)
  · rw [← mul_sub]
    exact rank_mul_le_right _ _

theorem form_approximation [NeZero d] {B N : Sq d} (hB : B.PosDef)
    (h : Nᴴ*B*N=B) {r : ℝ} (hr : 1 < r) :
    ∃ M : Sq d, ‖M‖ ≤ (r+1)/(r-1) ∧
      ((N-M).rank : ℝ) ≤ 2*r^2 * energy 1 B := by
  let U : Frame d := hB.1.eigenvectorUnitary
  let a := hB.1.eigenvalues
  have ha : ∀ i, 0 < a i := hB.eigenvalues_pos
  have he : B = resolve U a := hB.1.spectral_theorem
  rw [he] at h ⊢
  obtain ⟨W,hw⟩ := transport_unitary U ha h
  let x := fun k => Real.sqrt (a k)
  let y := fun k => (x k)⁻¹
  let T := resolve U (fun k => clipped r (a k) (y k))
  let S := resolve U (fun k => clipped r (a k) (x k))
  obtain ⟨hs,ht⟩ := clip_norm U hr ha
  refine ⟨T * W.val * S,?_,?_⟩
  · have h0 : 0 ≤ (r+1)/(r-1) := div_nonneg (by linarith) (by linarith)
    refine (norm_mul_le _ _).trans ?_
    rw [CStarRing.norm_mul_coe_unitary]
    exact (mul_le_mul ht hs (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt h0)
  · rw [hw,energy_diagonal U ha]
    refine (Nat.cast_le.mpr (rank_three (resolve U y) (resolve U x) T S W.val)).trans ?_
    rw [Nat.cast_add]
    have ht' := clip_rank U r a y
    have hs' := clip_rank U r a x
    change _ ≤ 2*r^2 * ∑ i, distortion (a i)
    unfold T S
    linarith

end BoundaryDomains.Forms
