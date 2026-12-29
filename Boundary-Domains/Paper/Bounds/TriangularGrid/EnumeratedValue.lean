import Theoretical.Bounds.TriangularGrid.GridCoverage
import Theoretical.Bounds.TriangularGrid.TraceScore
import Theoretical.Bounds.TriangularGrid.GridCount
import Paper.Foundations.Resources.Budget

/-! # Exact evaluation with simultaneous order and denominator caps -/

noncomputable section
namespace BoundaryDomains.Bounds.TriangleGrid

open Matrix FiniteTest Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type} {d b p q D B : ℕ}


open scoped ENat

variable [Fintype V] [DecidableEq V] (E : V → V → Prop) [DecidableRel E]

theorem search_le (D B p : ℕ) (hq : 0 < q) :
    (search E p q D B : ℝ) ≤ budgetValue E D B ((p:ℝ)/q) := by
  have ha : search E p q D B ∈ samples E p q D B := max'_mem _ _
  have hn : (0:ℝ) ≤ budgetValue E D B ((p:ℝ)/q) := budget_nonneg _ _ _ _
  rcases mem_insert.mp ha with hz|hi
  · rwa [hz,Rat.cast_zero]
  obtain ⟨⟨i,j,c⟩,_,he⟩ := mem_image.mp hi
  rw [← he]
  change ((if accept E p q c = true then amount c else 0 : ℚ):ℝ) ≤ _
  split
  · rename_i h
    have hd := Nat.succ_pos i.val
    have hb := Nat.succ_pos j.val
    rw [amount_eq c hq hd hb h]
    exact ((accept_iff c hq hd hb).mp h).le_budget hd (ENat.natCast_le_natCast.mpr i.isLt)
      (ENat.natCast_le_natCast.mpr j.isLt) (accepted_clears c hq hd hb h)
  · rwa [Rat.cast_zero]

theorem search_exact (D B p : ℕ) (hq : 0 < q) :
    (search E p q D B : ℝ) = budgetValue E D B ((p:ℝ)/q) := by
  apply le_antisymm (search_le E D B p hq)
  have he (y : ℚ) (hy : y ∈ samples E p q D B) : (y:ℝ) ≤ search E p q D B :=
    Rat.cast_le.mpr (le_max' _ _ hy)
  apply budget_le (by simpa using he 0 (mem_insert_self _ _))
  intro d hd hD b hB P hf hc
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.1.ne'
  obtain ⟨c,hc',rfl⟩ := table_digits hq hd hf hc
  rw [← amount_eq c hq hd hc.1 hc']
  apply he
  apply mem_insert_of_mem
  refine mem_image.mpr ⟨⟨⟨i,ENat.natCast_le_natCast.mp hD⟩,⟨j,ENat.natCast_le_natCast.mp hB⟩,c⟩,mem_univ _,?_⟩
  simp [reward,hc']

theorem enumeration (D B p : ℕ) (hq : 0 < q) :
    (search E p q D B : ℝ) = budgetValue E D B ((p:ℝ)/q) ∧
      Fintype.card (Trial V D B) ≤
        D*B*(2*B+1)^(Fintype.card V * D * (D+1) / 2) :=
  ⟨search_exact E D B p hq,trial_size V D B⟩

end BoundaryDomains.Bounds.TriangleGrid
