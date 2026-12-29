import Paper.Bounds.RowTransfer.CommonResidual

/-! # The forward and reverse order conversion on the same finite simple graph -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

open Compiler Program

variable {V J : Type} [Fintype V] [Fintype J]

theorem row_transfer (L : J → Row V) :
    ∃ H : SimpleGraph (GlobalGraph L),
      (∀ (d : ℕ) (z : ℝ) (Y : Table V d), 0 ≤ z → Feasible .complex Y →
        ∃ T : Table (GlobalGraph L) (11*d), Fits .complex H.Adj z T ∧
          totalRank T + 11*(∑ j, badCount ((L j).value Y) z) = globalQuota L*(11*d)) ∧
      ∀ (F : Coeff) (d : ℕ) (z : ℝ) (T : Table (GlobalGraph L) (11*d)),
        0 ≤ z → z ≤ 1/2^102 → Fits F H.Adj z T →
        ∃ Y : Table V d, Feasible .complex Y ∧
          totalRank T + 11*(∑ j, badCount ((L j).value Y) (2^107*z)) ≤
            globalQuota L*(11*d) := by
  refine ⟨undirected (globalEdge L) (global_irrefl L),?_,?_⟩
  · intro d z Y hz hy
    obtain ⟨T,ht,he⟩ := global_realize L hy hz
    exact ⟨T,(undirected_fits _ _ _).mpr ht,he⟩
  intro F d z T hz ht h
  exact residual_recovery L ((undirected_fits _ _ _).mp h) hz ht

end BoundaryDomains.Bounds.Experiment
