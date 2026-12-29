import Statement.Inverse.FiniteTrace.FactorDataII

/-! # Selecting a diverging number of simultaneous tests along a free ultrafilter -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V J I : Type} {w : Ultrafilter ℕ} {d k m n : ℕ}
  {A B C : SeqMat} {x y z : ℝ}

theorem diagonal_sampling (hw : (w : Filter ℕ) ≤ atTop)
    (T : ℕ → ℕ → Prop) (h : ∀ i, ∀ᶠ n in (w : Filter ℕ), T n i) :
    ∃ f : ℕ → ℕ, Tendsto f (w : Filter ℕ) atTop ∧
      ∀ᶠ n in (w : Filter ℕ), T n (f n) := by
  let L (n : ℕ) := (range (n+1)).filter (T n)
  let f (n : ℕ) := if h : (L n).Nonempty then (L n).max' h else 0
  have ht (i : ℕ) : ∀ᶠ n in (w : Filter ℕ), i ∈ L n := by
    filter_upwards [h i,(eventually_ge_atTop i).filter_mono hw] with n hn hu
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩
  refine ⟨f,tendsto_atTop.2 (fun i => ?_),?_⟩
  · filter_upwards [ht i] with n hn
    simp only [f,dite_eq_left (show (L n).Nonempty from ⟨i,hn⟩)]
    exact le_max' _ _ hn
  · filter_upwards [ht 0] with n hn
    have h₀ : (L n).Nonempty := ⟨0,hn⟩
    simp only [f,dite_eq_left h₀]
    exact (mem_filter.mp (max'_mem (L n) h₀)).2

end BoundaryDomains.Tracial
