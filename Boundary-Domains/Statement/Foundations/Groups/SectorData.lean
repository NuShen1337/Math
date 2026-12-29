import Statement.Foundations.Groups.RootData
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Coset coordinates for one central character of a finite group -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix

variable {G : Type} [Group G]

abbrev OrbitSpace (w : G) := G ⧸ Subgroup.zpowers w

def winding (w g : G) (i : OrbitSpace w) : ℤ :=
  Classical.choose (show ∃ k : ℤ, w^k = (g • i).out⁻¹ * (g * i.out) by
    rw [← Subgroup.mem_zpowers_iff,← QuotientGroup.eq,QuotientGroup.out_eq']
    change g • i = g • (QuotientGroup.mk i.out : OrbitSpace w)
    rw [QuotientGroup.out_eq'])

def cyclePhase (w : G) (ξ : unitary ℂ) (g : G) (i : OrbitSpace w) : unitary ℂ :=
  ξ ^ winding w g i

def sector (w : G) [DecidableEq (OrbitSpace w)] (ξ : unitary ℂ) (g : G) :
    Matrix (OrbitSpace w) (OrbitSpace w) ℂ :=
  Matrix.of fun i j => if i=g • j then (cyclePhase w ξ g j).val else 0

end BoundaryDomains.RootTable
