import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Counting columns above a real height -/

noncomputable section
namespace BoundaryDomains.Bounds.Level

open Finset MeasureTheory Set
open scoped Classical

variable {I V : Type} {L c : ℝ} {r : V → ℕ} {d : ℕ}

def step (a w : ℝ) : ℝ := (Ioo (0:ℝ) a).indicator (fun _ => (1:ℝ)) w

def count [Fintype I] (f : I → ℝ) (w : ℝ) : ℝ := ∑ i, step (f i) w

end BoundaryDomains.Bounds.Level
