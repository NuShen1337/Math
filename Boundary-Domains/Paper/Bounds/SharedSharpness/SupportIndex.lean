import Theoretical.Bounds.SharedSharpness.SplitInput
import Paper.Bounds.StackedInputs.SharedLattice

/-! # The product index for any family with disjoint column supports -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical Matrix
variable {d r p n : ℕ} {A : Block ℤ r d} {B : Block ℤ d r} {T : Block ℚ d d}

variable [Fact p.Prime]

variable {I : Type} {M : I → Block ℚ d d}

theorem independent_inputs (p : ℕ) [Fact p.Prime] (s : Finset I)
    (hd : ∀ i k, i ≠ k → ∀ u v j, M i u j = 0 ∨ M k v j = 0) :
    (s.inf (fun i => inputs (M i) p)).index = p ^ (∑ i ∈ s, length (M i) p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h := split_input (M := M) p s i fun k hk =>
      hd i k (by intro eq; exact hi (eq.symm ▸ hk))
    rw [Finset.inf_insert,Finset.sum_insert hi,AddSubgroup.index_inf,
      ← AddSubgroup.relIndex_sup_left _ (inputs (M i) p),h,
      AddSubgroup.relIndex_top_right,index_power,ih,pow_add]

theorem independent_length [Fintype I] (p : ℕ) [hp : Fact p.Prime]
    (hd : ∀ i k, i ≠ k → ∀ u v j, M i u j = 0 ∨ M k v j = 0) :
    Nat.log p (⨅ i, inputs (M i) p).index = ∑ i, length (M i) p := by
  have h := independent_inputs p univ hd
  simp only [Finset.inf_eq_iInf,mem_univ,iInf_true] at h
  rw [h,Nat.log_pow hp.out.one_lt]

theorem repeated_length (I : Type) [Fintype I] [Nonempty I] (T : Block ℚ d d)
    (p : ℕ) [Fact p.Prime] :
    Nat.log p (⨅ _ : I, inputs T p).index = (univ : Finset I).sup (fun _ => length T p) := by
  rw [iInf_const,Finset.sup_const univ_nonempty]
  rfl

end BoundaryDomains.Bounds.LocalIndex
