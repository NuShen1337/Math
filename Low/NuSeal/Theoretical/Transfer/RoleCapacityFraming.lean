import Theoretical.Transfer.RoleCapacityBudgets

/-! Capacity-fit witnesses for the fixed ordinary-circuit native format
inputs=lambda+1 and gates=lambda+3. These are parameter construction results,
not a claim that an arbitrary previously selected role fits every circuit. -/
namespace NuSeal.RoleCapacityBudgets
open WrapperResources

/-- After the actual input/gate dimension families are fixed and bounded, a
role can be chosen before any runtime data. Its bounds are exactly those used
by pin closure, native framing and actual-role sparse coverage. -/
theorem exists_native_framing_role (inputs gates : Nat → Nat)
    (hinputs : PolynomiallyBounded inputs) (hgates : PolynomiallyBounded gates) :
    ∃ role : Nat → Nat,
      PolynomiallyBounded role ∧
      (∀ N, N≤role N) ∧
      (∀ N, inputs N≤role N+1 ∧ 3+gates N≤role N+3) ∧
      ∃ D cutoff : Nat, 1≤D ∧ ∀ N, cutoff≤N → role N≤N^D := by
  obtain ⟨budget,hbudget⟩ := polynomiallyBounded_add hinputs hgates
  obtain ⟨D,cutoff,hD,hrole⟩ := capacityRole_actualRole_bounds budget
  refine ⟨capacityRole budget,capacityRole_polynomiallyBounded budget,
    originalIndex_le_capacityRole budget,?_,D,cutoff,hD,?_⟩
  · intro N
    have h := (hbudget N).trans_lt (budget_lt_capacityRole budget N)
    change inputs N + gates N < capacityRole budget N at h
    omega
  · intro N hN
    exact (hrole N hN).2

end NuSeal.RoleCapacityBudgets

#print axioms NuSeal.RoleCapacityBudgets.exists_native_framing_role
