import Statement.Foundations.Resources.GridBudget

/-! # Denominator allowance for a mesh of sixteen times the dimension -/

noncomputable section
namespace BoundaryDomains.Bounds.JointBudget

def allowance (n d : ℕ) (η : ℝ) : ℕ := (2 * ⌈16*(d:ℝ)/η⌉₊)^(2*n*d)

end BoundaryDomains.Bounds.JointBudget
