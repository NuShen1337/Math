import Paper.Bounds.Profiles.CloneRegion

/-! # The optimal score of a blow-up at fixed order and in all domains -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Filter Topology Matrix Plateau
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {E : V → V → Prop}
  {d n k l : ℕ} {z t s b : ℝ} {P : Table V d} {Q : Table V n}

variable [NeZero k] {F : Coeff}

omit [Fintype V] in
theorem copy_feasible (k : ℕ) (hp : Fits F E z P) :
    Fits F (copiesOf E k) z (fun v => P v.1) := by
  exact ⟨fun v => hp.proj v.1,fun v => hp.coeff v.1,fun u v h => hp.edge _ _ h⟩

omit [Fintype V] [NeZero k] in
theorem select_feasible {Y : Table (V × Fin k) d} (hy : Fits F (copiesOf E k) z Y)
    (f : V → Fin k) : Fits F E z (fun v => Y (v,f v)) := by
  exact ⟨fun _ => hy.proj _,fun _ => hy.coeff _,fun u v h => hy.edge (u,f u) (v,f v) h⟩

theorem copy_value_le {Y : Table (V × Fin k) d} (hy : Fits F (copiesOf E k) z Y) :
    score Y ≤ (k:ℝ)*optimum F E d z := by
  have hb : ∑ f : V → Fin k, score (fun v => Y (v,f v)) ≤
      (Fintype.card (V → Fin k):ℝ) * optimum F E d z := by
    exact (Finset.sum_le_sum fun f _ => (select_feasible hy f).le_optimum).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])
  have hh := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k)
  rw [choices_score,mul_left_comm (k:ℝ)] at hh
  exact le_of_mul_le_mul_left hh (Nat.cast_pos.mpr Fintype.card_pos)

theorem copies_at_order (F : Coeff) (E : V → V → Prop) (d : ℕ) (hz : 0 ≤ z) :
    optimum F (copiesOf E k) d z = (k:ℝ) * optimum F E d z := by
  apply le_antisymm
  · obtain ⟨Y,hy,h⟩ := optimum_attained F (copiesOf E k) d hz
    rw [← h]
    exact copy_value_le hy
  · obtain ⟨X,hx,h⟩ := optimum_attained F E d hz
    rw [← h,← score_copies]
    exact (copy_feasible k hx).le_optimum

theorem copies_envelope (F : Coeff) (E : V → V → Prop) (hz : 0 ≤ z) :
    envelope F (copiesOf E k) z = (k:ℝ) * envelope F E z := by
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (NeZero.pos _)
  apply le_antisymm
  · refine envelope_le hz fun d hd Y hy => (copy_value_le hy).trans ?_
    exact mul_le_mul_of_nonneg_left (optimum_le_envelope F E hd hz) hk.le
  · rw [mul_comm,← le_div_iff₀ hk]
    refine envelope_le hz fun d hd X hx => (le_div_iff₀ hk).mpr ?_
    rw [mul_comm,← score_copies]
    exact (copy_feasible k hx).le_envelope hd

theorem copies_soft (F : Coeff) (E : V → V → Prop) :
    soft F (copiesOf E k) = (k:ℝ) * soft F E := by
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (NeZero.pos _)
  apply le_antisymm
  · rw [mul_comm,← div_le_iff₀ hk]
    refine le_soft fun z hz => (div_le_iff₀ hk).mpr ?_
    rw [mul_comm,← copies_envelope F E hz.le]
    exact soft_le_envelope _ _ hz
  · refine le_soft fun z hz => ?_
    rw [copies_envelope F E hz.le]
    exact mul_le_mul_of_nonneg_left (soft_le_envelope F E hz) hk.le

theorem copies_gap (E : V → V → Prop) :
    gap (copiesOf E k) = (k:ℝ) * gap E := by
  rw [gap,gap,copies_soft,strict,strict,copies_envelope _ E le_rfl,mul_sub]

end BoundaryDomains.Bounds.Loss
