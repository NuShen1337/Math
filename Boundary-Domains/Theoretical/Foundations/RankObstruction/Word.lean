import Theoretical.Foundations.RankObstruction.RankCharge

/-! # Norm bounds away from a small-rank subspace along a whole word -/

noncomputable section
namespace BoundaryDomains.RankCost

open Matrix
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {ι : Type*}

theorem product_rank (U V : ι → Sq d) (w : List ι) :
    ((w.map U).prod - (w.map V).prod).rank ≤
      (w.map (fun i => (U i - V i).rank)).sum := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    refine (triangle _ (V i*(w.map U).prod) _).trans (Nat.add_le_add ?_ ?_)
    · rw [← sub_mul]
      exact rank_mul_le_left _ _
    · rw [← mul_sub]
      exact (rank_mul_le_right _ _).trans ih

theorem product_norm [NeZero d] (U : ι → Sq d) (w : List ι) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i ∈ w, ‖U i‖ ≤ b) : ‖(w.map U).prod‖ ≤ b^w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (h i (List.mem_cons_self ..))
      (ih (fun j hj => h j (List.mem_cons_of_mem i hj))) (norm_nonneg _) hb)

theorem sum_rank (U V : ι → Sq d) (w : List ι) {c : ℝ}
    (h : ∀ i ∈ w, ((U i - V i).rank : ℝ) ≤ c) :
    ((w.map (fun i => (U i - V i).rank)).sum : ℝ) ≤ w.length * c := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [add_mul,one_mul,add_comm]
    exact add_le_add (ih (fun j hj => h j (List.mem_cons_of_mem i hj))) (h i (List.mem_cons_self ..))

theorem outside_shift (X : Sq d) {a : ℂ} (ha : ‖X‖ < ‖a‖) : (shifted a X).rank = d := by
  have hp : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg X) ha
  have hh : ‖a⁻¹ • X‖ < 1 := by
    rw [norm_smul,norm_inv,inv_mul_lt_iff₀ hp,mul_one]
    exact ha
  have h : a ≠ 0 := norm_pos_iff.mp hp
  have he : shifted a X = (-a) • (1-a⁻¹ • X) := by
    rw [neg_smul,smul_sub,smul_smul,mul_inv_cancel₀ h,one_smul,neg_sub]
    rfl
  have hu : IsUnit (shifted a X) := by
    rw [he]
    exact (isUnit_one_sub_of_norm_lt_one hh).smul (Units.mk0 _ (neg_ne_zero.mpr h))
  rw [rank_of_isUnit _ hu,Fintype.card_fin]

theorem geometric_power (n : ℕ) (hn : 1 ≤ n) :
    ((16*(n:ℝ)+1)/(16*n-1))^n < 3/2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  let b : ℝ := (16*(n:ℝ)+1)/(16*n-1)
  have hb : 0 < b := div_pos (by linarith) (by linarith)
  have hp : 0 < 16*(n:ℝ)+1 := by linarith
  have he : b⁻¹=1+(-2/(16*n+1)) := by
    unfold b
    rw [inv_div]
    field_simp
    ring
  have hx : (-2:ℝ) ≤ -2/(16*n+1) := (le_div_iff₀ hp).mpr (by linarith)
  have hy : (2:ℝ)/3 < 1+n*(-2/(16*n+1)) := by
    rw [← mul_div_assoc]
    field_simp
    linarith
  have hz : (2:ℝ)/3 < (b^n)⁻¹ := by
    rw [← inv_pow,he]
    exact hy.trans_le (one_add_mul_le_pow hx n)
  change b^n < 3/2
  rw [← one_div,lt_div_iff₀ (pow_pos hb n)] at hz
  linarith

theorem word_shift [NeZero d] (U V : ι → Sq d) (w : List ι) (hw : 1 ≤ w.length)
    {c : ℝ} (hr : ∀ i ∈ w, ((U i - V i).rank : ℝ) ≤ c)
    (hb : ∀ i ∈ w, ‖V i‖ ≤ (16*(w.length:ℝ)+1)/(16*w.length-1))
    {a : ℂ} (ha : 3/2 ≤ ‖a‖) :
    (d:ℝ) ≤ (shifted a (w.map U).prod).rank + w.length*c := by
  have hn : (1:ℝ) ≤ w.length := by exact_mod_cast hw
  have hp := (product_norm V w (div_nonneg (by linarith) (by linarith)) hb).trans_lt
    ((geometric_power _ hw).trans_le ha)
  have ht := triangle (w.map V).prod (w.map U).prod (a • (1 : Sq d))
  rw [← neg_sub (w.map U).prod,neg] at ht
  have ht' : d ≤ (shifted a (w.map U).prod).rank +
      (w.map (fun i => (U i - V i).rank)).sum := by
    rw [add_comm]
    exact (outside_shift _ hp).symm.le.trans (ht.trans (Nat.add_le_add_right (product_rank U V w) _))
  exact (Nat.cast_le.mpr ht').trans (by rw [Nat.cast_add]; exact add_le_add le_rfl (sum_rank U V w hr))

end BoundaryDomains.RankCost
