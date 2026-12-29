import Paper.Inverse.TraceAlgebra.ScalarCenter
import Paper.Inverse.TraceAlgebra.ProductModels

/-! # Every trace in the unit interval occurs on a projection -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology Matrix Program
open scoped Matrix.Norms.L2Operator
variable {V J : Type*} {ω : Filter ℕ}

open Unitary
variable {d : ℕ}

theorem prescribed_rank {k : ℕ} (hk : k ≤ d) :
    ∃ P : Square d, IsProjection P ∧ P.rank = k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨_,diagonalPair_proj (projection_one k) (projection_zero l),?_⟩
  rw [diagonalPair_rank (projection_one k) (projection_zero l),rank_one,rank_zero,
    Fintype.card_fin,add_zero]

theorem approaching_rank (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (⌊x*n⌋₊:ℝ)/n) atTop (𝓝 x) := by
  have h₀ : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₁ := h₀.const_sub x
  rw [sub_zero] at h₁
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by positivity
    rw [le_div_iff₀ hn',sub_mul,div_mul_cancel₀ _ hn'.ne']
    linarith [Nat.lt_floor_add_one (x*n)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
      (Nat.floor_le (mul_nonneg hx (Nat.cast_nonneg _)))

theorem projection_trace (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop)
    (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    ∃ P : Product w, star P = P ∧ P*P = P ∧ tau w P = (x:ℂ) := by
  have hb (n : ℕ) : ⌊x*n⌋₊ ≤ n := by
    have h : x*n ≤ (n:ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hu
    exact Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le (mul_nonneg hx (Nat.cast_nonneg _))).trans h)
  choose P hp hr using fun n => prescribed_rank (hb n)
  let A : SeqMat := ⟨P,1,fun n => (hp n).norm_le_one⟩
  obtain ⟨h₁,h₂⟩ := projection_image (P:=A) w hp
  refine ⟨quotient w A,h₁,h₂,tendsto_nhds_unique (tau_limit w A) ?_⟩
  apply ((Complex.continuous_ofReal.tendsto _).comp ((approaching_rank x hx).mono_left hw)).congr
  intro n
  change (((⌊x*n⌋₊:ℝ)/n : ℝ):ℂ) = mean (P n)
  rw [mean_projection (hp n),hr]

theorem finite_isometry (X : Product ω) (h : star X * X = 1) :
    X * star X = 1 := by
  obtain ⟨A,rfl,hA⟩ := unitary_lift h
  exact (Unitary.mem_iff.mp (unitary_image ω hA)).2

end BoundaryDomains.Tracial
