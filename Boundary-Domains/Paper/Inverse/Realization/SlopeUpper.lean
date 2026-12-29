import Paper.Inverse.Realization.WindowFees

/-! # Bounding every secant above the plateau -/

noncomputable section
namespace BoundaryDomains.Plateau

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type*} [Fintype V] {E : V → V → Prop} {i : Aggregation} {d n k l : ℕ}
  {P : Table V d} {Q : Table V n} {x z q δ a b t : ℝ}

theorem readings_bdd (i : Aggregation) (E : V → V → Prop) (x : ℝ) :
    BddAbove (readings i E x) := by
  refine ⟨(Fintype.card V:ℝ),?_⟩
  rintro _ ⟨d,hd,P,_,_,rfl⟩
  exact score_le P

theorem readings_exist (i : Aggregation) (E : V → V → Prop) (hx : 0 ≤ x) :
    (readings i E x).Nonempty := by
  refine ⟨_,1,one_pos,0,(fits_zero .complex E 1 zero_le_one).proj,?_,rfl⟩
  exact (operator_bound i one_pos (fits_zero .complex E 1 (le_refl 0))).trans (by simpa using hx)

theorem full_quotient (h : (edges E).Nonempty) (hq : q < Fintype.card V) (i : Aggregation) :
    ((Fintype.card V:ℝ)-q)/fee i E ∈ quotients i E q := by
  refine ⟨1,one_pos,fun _ => 1,fun _ => projection_one 1,?_,?_⟩
  · rw [full_fee h]
    exact fee_pos h i
  · rw [full_score,full_fee h,max_eq_right (sub_nonneg.mpr hq.le)]

theorem repair_bound (h : (edges E).Nonempty) (hδ : 0 < δ) (he : envelope .complex E δ = q)
    (i : Aggregation) (hd : 0 < d) (hp : ∀ v, IsProjection (P v)) :
    max 0 (score P-q) ≤ (edges E).card / (fee i E * δ^2) * expense i E P := by
  obtain ⟨Q,hQ,hs⟩ := trace_to_window E P hp hδ
  have hq := (hQ.le_envelope hd).trans_eq he
  have h₀ := fee_pos h i
  have h₁ := nonnegative i E hp
  apply max_le (by positivity)
  refine le_trans (show score P-q ≤ traceError E P / δ^2 by linarith) ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (total_le i E P) (sq_nonneg δ)]

theorem slope_bounds (hδ : 0 < δ) (hq : q < Fintype.card V)
    (he : envelope .complex E δ = q) (i : Aggregation) :
    ((Fintype.card V:ℝ)-q)/fee i E ≤ slope i E q ∧
    slope i E q ≤ (edges E).card / (fee i E * δ^2) ∧ BddAbove (quotients i E q) := by
  have h := edge_exists hq he
  have hl := full_quotient h hq i
  have hu (a) (ha : a ∈ quotients i E q) : a ≤ (edges E).card / (fee i E * δ^2) := by
    obtain ⟨d,hd,P,hp,ht,rfl⟩ := ha
    exact (div_le_iff₀ ht).mpr (repair_bound h hδ he i hd hp)
  have hb : BddAbove (quotients i E q) := ⟨_,fun _ => hu _⟩
  exact ⟨le_csSup hb hl,csSup_le ⟨_,hl⟩ hu,hb⟩

theorem value_bound (hδ : 0 < δ) (hq : q < Fintype.card V)
    (he : envelope .complex E δ = q) (i : Aggregation) (hx : 0 ≤ x) :
    value i E x ≤ q + slope i E q * x := by
  have h := edge_exists hq he
  obtain ⟨hl,_,hb⟩ := slope_bounds hδ hq he i
  have hc : 0 < slope i E q := lt_of_lt_of_le (div_pos (sub_pos.mpr hq) (fee_pos h i)) hl
  apply csSup_le (readings_exist i E hx)
  rintro _ ⟨d,hd,P,hp,hx',rfl⟩
  rcases (nonnegative i E hp).eq_or_lt with hz|hz
  · have hu := repair_bound h hδ he i hd hp
    rw [← hz,mul_zero] at hu
    exact le_trans (show score P ≤ q by linarith [le_max_right (0:ℝ) (score P-q)])
      (le_add_of_nonneg_right (by positivity))
  · have hm := (div_le_iff₀ hz).mp (le_csSup hb
      (show max 0 (score P-q) / expense i E P ∈ quotients i E q from ⟨d,hd,P,hp,hz,rfl⟩))
    change max 0 (score P-q) ≤ slope i E q * expense i E P at hm
    linarith [le_max_right (0:ℝ) (score P-q),mul_le_mul_of_nonneg_left hx' hc.le]

end BoundaryDomains.Plateau
