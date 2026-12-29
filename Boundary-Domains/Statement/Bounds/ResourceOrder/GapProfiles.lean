import Statement.Bounds.Spectra.CostData

/-! # A two-point cap example and three inverse-cost profiles -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

/-- The simultaneous costs are (4,10) and (12,2). -/
def twoOrders : Experiment Bool :=
  ⟨fun x => if x then 12 else 4,fun _ => 0,fun _ => 1⟩

def twoPrices (x : Bool) : ℕ := if x then 2 else 10

/-- Cost may be constant or vary with the index of the approaching score. -/
def approaching (c : ℕ → ℝ) : Experiment ℕ :=
  ⟨c,fun _ => 0,fun j => 1-1/((j:ℝ)+1)⟩

def exactOne : Experiment Unit := ⟨fun _ => 1,fun _ => 0,fun _ => 1⟩

def openCost : Experiment ℕ := ⟨fun j => 1+1/((j:ℝ)+1),fun _ => 0,fun _ => 1⟩

end BoundaryDomains.Bounds.Experiment
