import Statement.Foundations.Experiments.Model
import Mathlib.Topology.Instances.ENat

/-! # Targets attainable at every positive tolerance only at growing cost -/

noncomputable section
namespace BoundaryDomains

open Filter Topology
open scoped ENat

variable {V : Type*} [Fintype V] {E : V → V → Prop}
variable {τ z w : ℝ} {F H : Coeff} {b d : ℕ}

def Escapes (F : Coeff) (E : V → V → Prop) (τ : ℝ) : Prop :=
  (∀ z : ℝ, 0 < z → cost F E z τ < ⊤) ∧
    Tendsto (fun z : ℝ => cost F E z τ) (𝓝[>] 0) (𝓝 ⊤)

end BoundaryDomains
