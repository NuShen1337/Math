import Theoretical.Foundations.EffectiveGraphs.PartitionRun

/-! # Finite disjunctions with a fixed set of alternatives -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A : Type} [Alphabet A] {X : Oracle} {I : Type}

theorem Computes.literal (p : I → Prop) (i : I) : Computes X (fun _ : A => p i) := by
  exact Run.const (flag p i)

theorem Computes.finite_choice [Fintype I] {r : A → I → Prop}
    (h : ∀ i, Computes X (fun a => r a i)) :
    Computes X (fun a => ∃ i, r a i) := by
  have aux (s : Finset I) : Computes X (fun a => ∃ i ∈ s, r a i) := by
    induction s using Finset.induction_on with
    | empty => exact Computes.reject.ext (by simp)
    | @insert i s _ ih => exact ((h i).or ih).ext (by simp)
  exact (aux Finset.univ).ext (by simp)

end BoundaryDomains.Effective
