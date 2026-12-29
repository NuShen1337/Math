import Statement.Inverse.Construction.SlopeData
import Theoretical.Foundations.Tables.DirectSum

/-! # An exact rational fraction of the combined dimension -/

noncomputable section
namespace BoundaryDomains.Plateau

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type*} [Fintype V] {E : V → V → Prop} {i : Aggregation} {d n k l : ℕ}
  {P : Table V d} {Q : Table V n} {x z q δ a b t : ℝ}

theorem rational_fraction (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ a < (k:ℝ)/(k+l:ℝ) ∧ (k:ℝ)/(k+l:ℝ) < b := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hab)
  let N := n+1
  let k := ⌊(N:ℝ)*a⌋₊ + 1
  have hn' : (0:ℝ) < N := by unfold N; positivity
  have hk : (N:ℝ)*a < k := by simpa only [k,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one ((N:ℝ)*a)
  have hk' : (k:ℝ) ≤ (N:ℝ)*a+1 := by
    simp only [k,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have hh := (div_lt_iff₀ hn').mp (show 1/(N:ℝ) < b-a by simpa [N] using hn)
  have hl : (k:ℝ) < (N:ℝ)*b := by linarith
  have hkn : k < N := by
    exact_mod_cast hl.trans_le (mul_le_of_le_one_right hn'.le hb)
  have he : (k:ℝ)+(↑(N-k):ℝ) = N := by exact_mod_cast Nat.add_sub_of_le hkn.le
  refine ⟨k,N-k,Nat.succ_pos _,by omega,?_,?_⟩
  · rw [he,lt_div_iff₀ hn',mul_comm]
    exact hk
  · rw [he,div_lt_iff₀ hn',mul_comm b]
    exact hl

theorem mixture_dimension (hd : 0 < d) (hn : 0 < n) (hk : 0 < k) (l : ℕ) :
    0 < d*(k*n)+n*(l*d) := by
  positivity

theorem mixture_ratio (hd : 0 < d) (hn : 0 < n) (hk : 0 < k)
    (ht : t = (k:ℝ)/(k+l:ℝ)) (a b : ℝ) :
    (a*(k*n:ℕ)+b*(l*d:ℕ)) / ((d*(k*n)+n*(l*d):ℕ):ℝ) =
      t*(a/d)+(1-t)*(b/n) := by
  have hp : (0:ℝ) < k+(l:ℝ) := by positivity
  have hq : (0:ℝ) < d*(k*n:ℝ)+n*(l*d:ℝ) := by positivity
  rw [ht]
  push_cast
  field_simp
  ring

theorem amplify_trace (k : ℕ) (A : Square d) : (amplify k A).trace = A.trace*k := by
  change (reindex finProdFinEquiv finProdFinEquiv (blockDiagonal fun _ : Fin k => A)).trace = _
  rw [reindex_trace,trace_blockDiagonal]
  simp [mul_comm]

theorem pair_trace (A : Square d) (B : Square n) :
    (diagonalPair (A,B)).trace = A.trace + B.trace := by
  change (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)).trace = _
  rw [reindex_trace]
  simp [Matrix.trace,Fintype.sum_sum_type]

omit [Fintype V] in
theorem mixture_proj (k l : ℕ) (hp : ∀ v, IsProjection (P v)) (hq : ∀ v, IsProjection (Q v)) :
    ∀ v, IsProjection (mixture k l P Q v) := by
  exact fun v => diagonalPair_proj
    (map_projection _ (amplify_mul _) (amplify_star _) (hp v))
    (map_projection _ (amplify_mul _) (amplify_star _) (hq v))

theorem mixture_score (hd : 0 < d) (hn : 0 < n) (hk : 0 < k)
    (ht : t = (k:ℝ)/(k+l:ℝ)) (hp : ∀ v, IsProjection (P v)) (hq : ∀ v, IsProjection (Q v)) :
    score (mixture k l P Q) = t*score P + (1-t)*score Q := by
  have hr (v) := diagonalPair_rank
    (map_projection _ (amplify_mul (k*n)) (amplify_star _) (hp v))
    (map_projection _ (amplify_mul (l*d)) (amplify_star _) (hq v))
  have he : totalRank (mixture k l P Q) = totalRank P*(k*n)+totalRank Q*(l*d) := by
    simp only [totalRank,mixture,hr,amplify_rank _ (hp _),amplify_rank _ (hq _),
      sum_add_distrib,← sum_mul]
  rw [score,he,Nat.cast_add,Nat.cast_mul,Nat.cast_mul (totalRank Q)]
  exact mixture_ratio hd hn hk ht _ _

omit [Fintype V] in
theorem mixture_overlap (hd : 0 < d) (hn : 0 < n) (hk : 0 < k)
    (ht : t = (k:ℝ)/(k+l:ℝ)) (P : Table V d) (Q : Table V n) (e : V × V) :
    overlap (mixture k l P Q) e = t*overlap P e + (1-t)*overlap Q e := by
  unfold overlap mixture
  rw [← map_mul,Prod.mk_mul_mk,← amplify_mul,← amplify_mul,pair_trace,amplify_trace,
    amplify_trace,Complex.add_re]
  simp only [Complex.mul_re,Complex.natCast_im,Complex.natCast_re,mul_zero,sub_zero]
  exact mixture_ratio hd hn hk ht _ _

end BoundaryDomains.Plateau
