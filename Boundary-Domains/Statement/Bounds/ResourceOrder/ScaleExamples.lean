import Statement.Bounds.Spectra.CostData

/-! # Identical integer prices with two different error scales -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

def scalePrice (α z : ℝ) : ℕ := ⌈Real.exp (z ^ (-α))⌉₊

def priced (α : ℝ) (e : ℝ → ℝ) : Experiment (Set.Ioc (0 : ℝ) 1) :=
  ⟨fun u => scalePrice α u.val,fun u => e u.val,fun _ => 1⟩

end BoundaryDomains.Bounds.Experiment
