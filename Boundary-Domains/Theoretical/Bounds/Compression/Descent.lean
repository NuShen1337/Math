import Theoretical.Bounds.Compression.Minimum

/-! # The loss at a joint minimum must vanish -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {V : Type*} {m d : ℕ} {r : V → ℕ}
  {X : Frames K d r} {Y : Frames K m r} {T : Finset (V × V)}
  {θ p l : Coefficients V}

theorem vary_coefficients (ht : Admissible l θ) (hp : Admissible l p)
    (hmin : ∀ q, Admissible l q → loss T X Y θ ≤ loss T X Y q) :
    0 ≤ ∑ e ∈ T, pair (residual X Y θ e) (θ e • cross X e - p e • cross X e) := by
  refine minimum_variation T (residual X Y θ)
    (fun e _ => θ e • cross X e - p e • cross X e) (fun _ => continuousAt_const) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with s hs hs'
  have hs0 : 0 ≤ s := le_of_lt hs
  have hs1 : 0 ≤ 1-s := sub_nonneg.mpr (le_of_lt hs')
  let q := fun e => (1-s)*θ e + s*p e
  have hq : Admissible l q := by
    intro e
    dsimp [q]
    constructor
    · linarith [mul_le_mul_of_nonneg_left (ht e).1 hs1,mul_le_mul_of_nonneg_left (hp e).1 hs0]
    · linarith [mul_le_mul_of_nonneg_left (ht e).2 hs1,mul_le_mul_of_nonneg_left (hp e).2 hs0]
  refine (hmin q hq).trans_eq (Finset.sum_congr rfl fun e _ => ?_)
  congr 1
  unfold residual q
  module

theorem vary_frames [Fintype V] (hy : Ortho Y) (H : Frames K m r)
    (horth : ∀ v, (Y v)ᴴ * H v = 0)
    (hcross : ∀ e ∈ T, (Y e.1)ᴴ * H e.2 = 0 ∧ (Y e.2)ᴴ * H e.1 = 0)
    (hmin : ∀ Z : Frames K m r, Ortho Z → loss T X Y θ ≤ loss T X Z θ) :
    0 ≤ ∑ e ∈ T, pair (residual X Y θ e) (changeBlock (cross Y e) (H e.1) (H e.2)) := by
  have h := minimum_variation T (residual X Y θ)
    (fun e => variation (cross Y e) (H e.1) (H e.2))
    (fun e => variation_continuous _ _ _)
  simp only [variation_zero] at h
  apply h
  have hu : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ v, IsUnit (weight (H v) s).det :=
    eventually_all.mpr fun _ => weight_unit _
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs'
  have hn : 0 ≤ s := le_of_lt hs'
  let Z : Frames K m r := fun v => move (Y v) (H v) s
  have ho : Ortho Z := fun v => move_ortho (hy v) (horth v) hn (hs v)
  refine (hmin Z ho).trans_eq (Finset.sum_congr rfl fun e he => ?_)
  congr 1
  unfold residual cross Z
  rw [move_cross (hcross e he).1 (hcross e he).2 hn (hs e.1) (hs e.2)]
  abel

theorem loss_zero [Fintype V] (hx : Ortho X) (hy : Ortho Y) (ht : Admissible l θ)
    (Q : V → Block K m m) (hq : ∀ v, IsProjection (Q v)) (hk : ∀ v, 0 < (Q v).rank)
    (ho : ∀ v, (Y v)ᴴ * Q v = 0)
    (he : ∀ e ∈ T, (Y e.1)ᴴ * Q e.2 = 0 ∧ (Y e.2)ᴴ * Q e.1 = 0)
    (hb : Admissible l (fun e => beta (Q e.1) (Q e.2)))
    (hmin : ∀ (Z : Frames K m r) (p : Coefficients V), Ortho Z → Admissible l p →
        loss T X Y θ ≤ loss T X Z p) : loss T X Y θ = 0 := by
  let b := fun e : V × V => beta (Q e.1) (Q e.2)
  let H := fun i : Fin m × Fin d => fun v => direction (Q v) (X v) i
  let A := residual X Y θ
  have hdir (i : Fin m × Fin d) :
      0 ≤ ∑ e ∈ T, pair (A e) (changeBlock (cross Y e) (H i e.1) (H i e.2)) :=
    vary_frames hy (H i) (fun v => direction_orthogonal (ho v) _ _)
      (fun e h => ⟨direction_orthogonal (he e h).1 _ _,direction_orthogonal (he e h).2 _ _⟩)
      (fun Z hz => hmin Z θ hz ht)
  have hs := Finset.sum_nonneg (s := Finset.univ) fun i _ => hdir i
  rw [Finset.sum_comm] at hs
  have hsum (e : V × V) :
      (∑ i, pair (A e) (changeBlock (cross Y e) (H i e.1) (H i e.2))) =
      4 * pair (A e) (b e • cross X e - cross Y e) := by
    rw [← pair_sum]
    unfold H
    rw [change_sum (hq e.1) (hq e.2) (hk e.1) (hk e.2) (hx e.1) (hx e.2),pair_smul]
    rfl
  simp_rw [hsum] at hs
  rw [← Finset.mul_sum] at hs
  have ht' := vary_coefficients ht hb (fun p hp => hmin Y p hy hp)
  have hneg : (∑ e ∈ T, pair (A e) (b e • cross X e - cross Y e)) +
      (∑ e ∈ T, pair (A e) (θ e • cross X e - b e • cross X e)) = -loss T X Y θ := by
    rw [← Finset.sum_add_distrib,loss,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    change _ = -pair (A e) (cross Y e - θ e • cross X e)
    rw [pair_sub,pair_sub,pair_sub]
    ring
  have hlo : 0 ≤ loss T X Y θ := Finset.sum_nonneg fun _ _ => energy_nonneg _
  change 0 ≤ ∑ e ∈ T, pair (A e) (θ e • cross X e - b e • cross X e) at ht'
  linarith

end BoundaryDomains.Bounds
