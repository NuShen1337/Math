import Theoretical.Bounds.LayerPrice.FiniteHeights

/-! # Exact integration on a finite partition into half-open intervals -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Finset MeasureTheory
open scoped Classical

theorem split_integral (f : ℝ → ℝ) (S : Finset ℝ) (a b : ℝ) (hab : a < b)
    (hf : IntegrableOn f (Set.Ico a b))
    (hc : ∀ x ∈ Set.Ico a b, ∀ y ∈ Set.Ico a b,
      (∀ t ∈ S, x < t ↔ y < t) → f x = f y) :
    ∃ P : Finset (ℝ × ℝ),
      (∀ u ∈ P, a ≤ u.1 ∧ u.1 < u.2 ∧ u.2 ≤ b ∧
        ∀ x ∈ Set.Ico u.1 u.2, f x = f u.1) ∧
      (∀ x : ℝ, x ∈ Set.Ico a b ↔ ∃ u ∈ P, x ∈ Set.Ico u.1 u.2) ∧
      (∫ x in Set.Ico a b, f x) = ∑ u ∈ P, (u.2-u.1)*f u.1 := by
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    have h (x : ℝ) (hx : x ∈ Set.Ico a b) : f x = f a :=
      hc x hx a ⟨le_rfl,hab⟩ (by simp)
    refine ⟨{(a,b)},?_,by simp,?_⟩
    · simp only [mem_singleton,forall_eq,le_refl,hab,true_and]
      exact h
    simp only [sum_singleton]
    rw [setIntegral_congr_fun (g:=fun _ => f a) measurableSet_Ico h,
      setIntegral_const,Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr hab.le),smul_eq_mul]
  | @insert t S _ ih =>
    by_cases ht : a < t ∧ t < b
    · obtain ⟨ha,hb⟩ := ht
      have hl : Set.Ico a t ⊆ Set.Ico a b := fun _ hx => ⟨hx.1,hx.2.trans hb⟩
      have hr : Set.Ico t b ⊆ Set.Ico a b := fun _ hx => ⟨ha.le.trans hx.1,hx.2⟩
      have h₁ := hf.mono_set hl
      have h₂ := hf.mono_set hr
      obtain ⟨P,hp,ep,ip⟩ := ih a t ha h₁ (by
        intro x hx y hy hv
        apply hc x (hl hx) y (hl hy)
        intro s hs
        rcases mem_insert.mp hs with rfl | hs
        · exact iff_of_true hx.2 hy.2
        exact hv s hs)
      obtain ⟨Q,hq,eq,iq⟩ := ih t b hb h₂ (by
        intro x hx y hy hv
        apply hc x (hr hx) y (hr hy)
        intro s hs
        rcases mem_insert.mp hs with rfl | hs
        · exact iff_of_false (not_lt.mpr hx.1) (not_lt.mpr hy.1)
        exact hv s hs)
      have hd : Disjoint P Q := by
        apply Finset.disjoint_left.mpr
        intro u hu hv
        exact (hp u hu).2.1.not_ge ((hp u hu).2.2.1.trans (hq u hv).1)
      refine ⟨P ∪ Q,?_,?_,?_⟩
      · intro u hu
        rcases mem_union.mp hu with hu|hu
        · obtain ⟨h₃,h₄,h₅,h₆⟩ := hp u hu
          exact ⟨h₃,h₄,h₅.trans hb.le,h₆⟩
        obtain ⟨h₃,h₄,h₅,h₆⟩ := hq u hu
        exact ⟨ha.le.trans h₃,h₄,h₅,h₆⟩
      · intro x
        rw [← Set.Ico_union_Ico_eq_Ico ha.le hb.le,Set.mem_union,ep,eq]
        simp only [mem_union,or_and_right,exists_or]
      rw [← Set.Ico_union_Ico_eq_Ico ha.le hb.le,
        setIntegral_union _ measurableSet_Ico h₁ h₂,ip,iq,sum_union hd]
      exact Set.Ico_disjoint_Ico.mpr ((min_le_left t b).trans (le_max_right a t))
    apply ih a b hab hf
    intro x hx y hy hv
    apply hc x hx y hy
    intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · rcases le_total s a with hu|hu
      · exact iff_of_false (not_lt.mpr (hu.trans hx.1)) (not_lt.mpr (hu.trans hy.1))
      rcases hu.eq_or_lt with rfl | hu
      · exact iff_of_false (not_lt.mpr hx.1) (not_lt.mpr hy.1)
      have hb : b ≤ s := le_of_not_gt fun h => ht ⟨hu,h⟩
      exact iff_of_true (hx.2.trans_le hb) (hy.2.trans_le hb)
    exact hv s hs

end BoundaryDomains.Bounds.Budget
