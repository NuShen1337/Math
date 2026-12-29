import Paper.Bounds.JointBudgets.InterleavedCaps

/-! # Divergent caps with different odd and even limits -/

noncomputable section
namespace BoundaryDomains.Bounds.JointBudget

open Filter Topology GridCost Patterns
open scoped ENat Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
  {d n B M : ℕ} {η z τ : ℝ} {P : Table V d}

theorem alternating (E : V → V → Prop) :
    ∃ (D b : ℕ → ℕ) (u : ℕ → ℝ), StrictMono D ∧ StrictMono b ∧ StrictAnti u ∧
      Tendsto D atTop atTop ∧ Tendsto b atTop atTop ∧ Tendsto u atTop (𝓝[>] 0) ∧
      let W := fun n => budgetValue E (D n) (b n) (u n)
      Tendsto (fun j => W (2*j+1)) atTop (𝓝 (strict .rational E)) ∧
      Tendsto (fun j => W (2*j)) atTop (𝓝 (soft .complex E)) ∧
      (strict .rational E ≠ soft .complex E → ¬ ∃ c, Tendsto W atTop (𝓝 c)) := by
  obtain ⟨D,b,u,hD,hb,hu,ht,he,ho⟩ := interleaved_caps E
  let W := fun n => budgetValue E (D n) (b n) (u n)
  have he' : Tendsto (fun j : ℕ => 2*j) atTop atTop :=
    (strictMono_nat_of_lt_succ (by intro n; omega)).tendsto_atTop
  have ho' : Tendsto (fun j : ℕ => 2*j+1) atTop atTop :=
    (strictMono_nat_of_lt_succ (by intro n; omega)).tendsto_atTop
  have hl : Tendsto (fun j => W (2*j+1)) atTop (𝓝 (strict .rational E)) :=
    strict_schedule E (hD.tendsto_atTop.comp ho') (hb.tendsto_atTop.comp ho')
      (Eventually.of_forall fun j => ⟨(ho j).1.le,(ho j).2⟩)
  have hr : Tendsto (fun j => W (2*j)) atTop (𝓝 (soft .complex E)) :=
    soft_schedule (D := fun j => D (2*j)) (b := fun j => b (2*j)) E
      (ht.comp he') ((eventually_gt_atTop 0).mono he)
  refine ⟨D,b,u,hD,hb,hu,hD.tendsto_atTop,hb.tendsto_atTop,ht,hl,hr,?_⟩
  rintro hne ⟨c,hc⟩
  exact hne ((tendsto_nhds_unique hl (hc.comp ho')).trans
    (tendsto_nhds_unique hr (hc.comp he')).symm)

end BoundaryDomains.Bounds.JointBudget
