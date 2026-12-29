import Paper.Bounds.Profiles.LossMixture
import Theoretical.Inverse.Orders.SlowIndex

/-! # Placing the joint readings at a prescribed physical order -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Filter Topology Matrix Plateau
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {E : V → V → Prop}
  {d n k l : ℕ} {z t s b : ℝ} {P : Table V d} {Q : Table V n}

theorem scaled_reading (hd : 0 < d) (k r : ℕ) (a : ℝ) :
    (a*k)/((d*k+r:ℕ):ℝ) = ((d:ℝ)*k / ((d*k+r:ℕ):ℝ)) * (a/d) := by
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  congr 1
  field_simp

theorem padded_sample (E : V → V → Prop) (hd : 0 < d) (hp : ∀ v, IsProjection (P v))
    (k r : ℕ) :
    sample E (fun v => diagonalPair (amplify k (P v),(0 : Square r))) =
      ((d:ℝ)*k/((d*k+r:ℕ):ℝ)) • sample E P := by
  have hr v := diagonalPair_rank (map_projection _ (amplify_mul k) (amplify_star k) (hp v))
    (projection_zero r)
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · have hh : totalRank (fun v => diagonalPair (amplify k (P v),(0 : Square r))) =
        totalRank P*k := by
      simp only [totalRank,hr,amplify_rank k (hp _),rank_zero,add_zero,Finset.sum_mul]
    simp only [sample,Prod.smul_fst,score,smul_eq_mul,hh,Nat.cast_mul (totalRank P)]
    exact scaled_reading hd k r _
  · simp only [sample,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,price,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [← map_mul,Prod.mk_mul_mk,Matrix.zero_mul,← amplify_mul,Program.pair_rank,
      rank_zero,add_zero,← Factor.repeat_eq,Factor.repeat_rank,Nat.cast_mul]
    exact scaled_reading hd k r _
  · simp only [sample,Prod.smul_snd,smul_eq_mul,← total_error,expense,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [overlap,← map_mul,Prod.mk_mul_mk,← amplify_mul,pair_trace,
      trace_zero,add_zero,amplify_trace,Complex.mul_re,Complex.natCast_im,Complex.natCast_re,
      mul_zero,sub_zero]
    exact scaled_reading hd k r _

theorem place_sample (E : V → V → Prop) (hd : 0 < d) (hp : ∀ v, IsProjection (P v))
    (k r : ℕ) (he : d*k+r = n) :
    ∃ Y : Table V n, (∀ v, IsProjection (Y v)) ∧
      sample E Y = ((d:ℝ)*k/n) • sample E P := by
  subst n
  exact ⟨_,fun v => diagonalPair_proj
    (map_projection _ (amplify_mul k) (amplify_star k) (hp v)) (projection_zero r),
    padded_sample E hd hp k r⟩

theorem every_order {x : ℝ × ℝ} (hx : x ∈ region E) :
    ∃ Y : ∀ n, Table V n, (∀ n v, IsProjection (Y n v)) ∧
      Tendsto (fun n => sample E (Y n)) atTop (𝓝 (x,0)) := by
  obtain ⟨a,X,ha,hp,hs,hb,ht⟩ := region_iff.mp hx
  obtain ⟨j,b,r,hj,_,he,_,hr⟩ := Program.slow_repetition a ha
  choose Y hy hh using fun n => place_sample E (ha (j n)) (hp (j n)) (b n) (r n) (he n).1
  have h : Tendsto (fun n => (a (j n):ℝ)*b n/n) atTop (𝓝 (1:ℝ)) := by
    have h₀ := hr.const_sub 1
    rw [sub_zero] at h₀
    apply h₀.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hi : (a (j n):ℝ)*b n + r n = (n:ℝ) := by exact_mod_cast (he n).1
    rw [eq_div_iff (by positivity : (n:ℝ) ≠ 0),sub_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
    linarith
  have h₁ : Tendsto (fun n => sample E (X n)) atTop (𝓝 (x,0)) :=
    (hs.prodMk_nhds hb).prodMk_nhds ht
  have h₂ := h.smul (h₁.comp hj)
  rw [one_smul] at h₂
  exact ⟨Y,hy,h₂.congr fun n => (hh n).symm⟩

theorem prescribed_orders {ι : Type*} {ω : Filter ι} [ω.NeBot] {D : ι → ℕ}
    (hD : Tendsto D ω atTop) {x : ℝ × ℝ} :
    x ∈ region E ↔ ∃ Y : ∀ i, Table V (D i),
      (∀ i v, IsProjection (Y i v)) ∧ Tendsto (fun i => sample E (Y i)) ω (𝓝 (x,0)) := by
  constructor
  · intro hx
    obtain ⟨Z,hZ,hl⟩ := every_order hx
    exact ⟨fun i => Z (D i),fun i => hZ _,hl.comp hD⟩
  · rintro ⟨Y,hY,hl⟩
    change (x,0) ∈ closure (finiteProfiles E)
    refine isClosed_closure.mem_of_tendsto hl ?_
    filter_upwards [hD.eventually (eventually_gt_atTop 0)] with i hi
    exact subset_closure ⟨D i,hi,Y i,hY i,rfl⟩

end BoundaryDomains.Bounds.Loss
