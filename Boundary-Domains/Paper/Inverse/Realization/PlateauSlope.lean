import Paper.Inverse.Realization.SlopeMix

/-! # Volume II, Theorem 23.2. The limiting slope from the positive side of an operator-norm plateau -/

noncomputable section
namespace BoundaryDomains.Plateau

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type*} [Fintype V] {E : V → V → Prop} {i : Aggregation} {d n k l : ℕ}
  {P : Table V d} {Q : Table V n} {x z q δ a b t : ℝ}

theorem right_limit (hδ : 0 < δ) (hq : q < Fintype.card V)
    (he : ∀ z, 0 < z → z ≤ δ → envelope .complex E z = q) (i : Aggregation) :
    Tendsto (fun x => (value i E x-q)/x) (𝓝[>] 0) (𝓝 (slope i E q)) := by
  have h := edge_exists hq (he δ hδ le_rfl)
  obtain ⟨hl,_,hb⟩ := slope_bounds hδ hq (he δ hδ le_rfl) i
  have hc : 0 < slope i E q := lt_of_lt_of_le (div_pos (sub_pos.mpr hq) (fee_pos h i)) hl
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hlt : max 0 a < slope i E q := max_lt hc ha
    obtain ⟨r,⟨d,hd,P,hp,ht,rfl⟩,hr⟩ :=
      (lt_csSup_iff hb ⟨_,full_quotient h hq i⟩).mp hlt
    have hs : q < score P := by
      by_contra! hs
      rw [max_eq_left (sub_nonpos.mpr hs),zero_div] at hr
      exact (le_max_left _ _).not_gt hr
    rw [max_eq_right (sub_nonneg.mpr hs.le)] at hr
    have hv := (le_max_right _ _).trans_lt hr
    filter_upwards [Ioc_mem_nhdsGT ht] with x hx
    have h₁ := secant hδ h he hd hp hs hx.1 hx.2
    rw [lt_div_iff₀ hx.1]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hv hx.1) ?_
    rw [show (score P-q)/expense i E P*x = x/expense i E P*(score P-q) by ring]
    linarith
  · intro b hb
    filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
    have hu := value_bound hδ hq (he δ hδ le_rfl) i hx.1.le
    exact lt_of_le_of_lt ((div_le_iff₀ hx.1).mpr (by linarith : value i E x-q ≤ slope i E q*x)) hb

theorem positive_window (hδ : 0 < δ) (hq : q < Fintype.card V)
    (he : ∀ z, 0 < z → z ≤ δ → envelope .complex E z = q)
    (i : Aggregation) (hx : 0 < x) : q < value i E x := by
  have h := edge_exists hq (he δ hδ le_rfl)
  have hf := full_fee h i
  have hp : ∀ _ : V, IsProjection (1 : Square 1) := fun _ => projection_one 1
  rcases le_total x (fee i E) with h₁|h₁
  · have h₂ := secant (i := i) (P := fun _ => 1) hδ h he one_pos hp
      (by rw [full_score]; exact hq) hx (h₁.trans_eq hf.symm)
    rw [full_score,hf] at h₂
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (div_pos hx (fee_pos h i))
      (sub_pos.mpr hq))) h₂
  · apply hq.trans_le
    exact le_csSup (readings_bdd _ _ _) ⟨1,one_pos,fun _ => 1,hp,hf.le.trans h₁,full_score _⟩

theorem slope_at_plateau (hδ : 0 < δ) (hq : q < Fintype.card V)
    (he : ∀ z, 0 < z → z ≤ δ → envelope .complex E z = q) (i : Aggregation) :
    0 < (edges E).card ∧ 0 < fee i E ∧
    ((Fintype.card V:ℝ)-q)/fee i E ≤ slope i E q ∧
    slope i E q ≤ (edges E).card / (fee i E * δ^2) ∧
    Tendsto (fun x => (value i E x-q)/x) (𝓝[>] 0) (𝓝 (slope i E q)) ∧
    ∀ x, 0 < x → q < value i E x := by
  have h := edge_exists hq (he δ hδ le_rfl)
  obtain ⟨hl,hu,_⟩ := slope_bounds hδ hq (he δ hδ le_rfl) i
  exact ⟨card_pos.mpr h,fee_pos h i,hl,hu,right_limit hδ hq he i,
    fun _ => positive_window hδ hq he i⟩

end BoundaryDomains.Plateau
