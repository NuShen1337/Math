import Theoretical.Foundations.Costs.SupportCut
import Paper.Foundations.Packing.JoinStrict
import Paper.Foundations.Resources.Limits

/-! # A finite-window estimate for a join and its limiting value -/

noncomputable section
namespace BoundaryDomains

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V W : Type*} [Fintype V] {d : ℕ} {P : Table V d} {Q : Table W d}
  {z r w : ℝ}

/-- A spectral cut of the sum separates all ranges at once. Neither
the rank loss nor an exceptional set of vertices needs to be discarded. -/
theorem separate_join (hp : ∀ i, IsProjection (P i))
    (hc : ∀ i j, ‖P i * Q j‖ ≤ z) (hr : 0 < r)
    (hz : Fintype.card V * z ≤ r^3) :
    ∃ E : Square d, IsProjection E ∧
      (∀ i, ‖(1-E)*P i‖ ≤ r) ∧ (∀ j, ‖E * Q j‖ ≤ r) := by
  let A := ∑ i, P i
  have hA : A.PosSemidef := posSemidef_sum _ fun i _ => (hp i).positive
  obtain ⟨E,X,he,hb,hx,hn⟩ := support_threshold hA (by positivity : 0 < r^2)
  refine ⟨E,he,fun i => small_complement (hp i) he ?_ hr.le hb,fun j => ?_⟩
  · exact Finset.single_le_sum (f := P) (fun u _ => (hp u).positive.nonneg)
      (Finset.mem_univ _)
  · have h : ‖A * Q j‖ ≤ r^3 := by
      unfold A
      rw [Matrix.sum_mul]
      apply (norm_sum_le _ _).trans
      exact (Finset.sum_le_sum (fun i _ => hc i j)).trans (by simpa using hz)
    rw [← hx,Matrix.mul_assoc]
    refine (norm_mul_le _ _).trans ((mul_le_mul hn h (norm_nonneg _) (by positivity)).trans ?_)
    exact le_of_eq (by field_simp)

theorem join_radii (V : Type*) [Fintype V] (hw : 0 < w) :
    ∃ z r : ℝ, 0 < z ∧ 0 < r ∧ r < 1 ∧ Fintype.card V * z ≤ r^3 ∧
      (z+r^2)/(1-r^2) ≤ w := by
  let r := min (1/2) (w/4)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have h₁ : r ≤ 1/2 := min_le_left _ _
  have h₂ : r ≤ w/4 := min_le_right _ _
  let n : ℝ := Fintype.card V
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let z := r^3/(n+1)
  have hz : 0 < z := by unfold z; positivity
  have h₃ : (n+1)*z = r^3 := by unfold z; field_simp
  refine ⟨z,r,hz,hr,by linarith,show n*z ≤ _ from by linarith,?_⟩
  have h₄ : 2*r^2 ≤ r := by nlinarith
  have h₅ : r^3 ≤ r^2 := by nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 1-r by linarith)]
  have h₆ : 1/2 ≤ 1-r^2 := by nlinarith
  apply (div_le_iff₀ (by linarith : 0 < 1-r^2)).mpr
  nlinarith [mul_nonneg hn hz.le,mul_le_mul_of_nonneg_left h₆ hw.le]

variable [Fintype W]

theorem join_window_bound (G : SimpleGraph V) (H : SimpleGraph W) (F : Coeff) (hw : 0 < w) :
    ∃ z : ℝ, 0 < z ∧ envelope F (graphJoin G H).Adj z ≤
      max (envelope .complex G.Adj w) (envelope .complex H.Adj w) := by
  obtain ⟨z,r,hz,hr,hu,hn,he⟩ := join_radii V hw
  have hpos : 0 ≤ (z+r^2)/(1-r^2) := div_nonneg (by positivity) (by nlinarith)
  refine ⟨z,hz,envelope_le hz.le fun d hd T ht => ?_⟩
  obtain ⟨hl,_,hc⟩ := fits_join_iff.mp ht
  obtain ⟨E,hE,hi,hj⟩ := separate_join (Q := fun j => T (.inr j)) hl.proj hc hr hn
  exact join_split_bound ht hd hE hu hi hj (envelope_mono _ _ hpos he)
    (envelope_mono _ _ hpos he)

theorem soft_join (G : SimpleGraph V) (H : SimpleGraph W) (F : Coeff) :
    soft F (graphJoin G H).Adj = max (soft F G.Adj) (soft F H.Adj) := by
  apply le_antisymm
  · rw [soft_invariant F G.Adj,soft_invariant F H.Adj]
    apply ge_of_tendsto ((envelope_tendsto .complex G.Adj).max
      (envelope_tendsto .complex H.Adj))
    filter_upwards [self_mem_nhdsWithin] with w hw
    obtain ⟨z,hz,ht⟩ := join_window_bound G H F hw
    exact (soft_le_envelope _ _ hz).trans ht
  · exact le_soft fun z hz => (max_le_max (soft_le_envelope _ _ hz)
      (soft_le_envelope _ _ hz)).trans (join_lower G H F hz.le)

end BoundaryDomains
