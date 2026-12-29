import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Theoretical.Bounds.LocalIndex.LocalQuotient
import Theoretical.Bounds.Smith.MaxPole

/-! # Splitting an integral input along disjoint column supports -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical Matrix
variable {d r p n : ℕ} {A : Block ℤ r d} {B : Block ℤ d r} {T : Block ℚ d d}

variable [Fact p.Prime]

variable {I : Type} {M : I → Block ℚ d d}

theorem input_zero (x : Fin d → ℤ_[p]) (h : ∀ i j, T i j = 0 ∨ x j = 0) :
    x ∈ inputs T p := by
  refine ⟨0,fun i => ?_⟩
  change (∑ j, Rat.castHom ℚ_[p] (T i j) * (x j : ℚ_[p])) = 0
  refine sum_eq_zero fun j _ => ?_
  rcases h i j with hz | hz <;> simp [hz]

theorem split_input (p : ℕ) [Fact p.Prime] (s : Finset I) (i : I)
    (h : ∀ k ∈ s, ∀ u v j, M i u j = 0 ∨ M k v j = 0) :
    inputs (M i) p ⊔ s.inf (fun k => inputs (M k) p) = ⊤ := by
  apply top_unique
  intro x _
  let y : Fin d → ℤ_[p] := fun j => if ∀ u, M i u j = 0 then x j else 0
  refine AddSubgroup.mem_sup.mpr ⟨y,input_zero y ?_,x-y,?_,add_sub_cancel _ _⟩
  · intro u j
    by_cases hz : ∀ t, M i t j = 0
    · exact Or.inl (hz u)
    exact Or.inr (by simp [y,hz])
  rw [Finset.inf_eq_iInf]
  refine AddSubgroup.mem_iInf.mpr fun k => AddSubgroup.mem_iInf.mpr fun hk => ?_
  apply input_zero
  intro v j
  by_cases hv : M k v j = 0
  · exact Or.inl hv
  have hz : ∀ u, M i u j = 0 := fun u => (h k hk u v j).resolve_right hv
  exact Or.inr (by simp [y,hz])

end BoundaryDomains.Bounds.LocalIndex
