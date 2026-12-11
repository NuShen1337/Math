import Theoretical.Encryption.WrapperResources

/-! Explicit non-circular native role choices from already established component
budgets. These constructions do not replace any supplied role map: they prove
that the next stage can choose a legal role after its input sizes are fixed.
Neither a concrete instance, a witness nor a good-index predicate is queried. -/
namespace NuSeal.RoleCapacityBudgets
open WrapperResources

/-- Fixed arithmetic in N and an earlier chosen component monomial. -/
def capacityRole (budget : Monomial) (N : Nat) : Nat := N + budget.eval N + 1

def roleBudget (budget : Monomial) : Monomial :=
  (({coefficient := 1, degree := 1} : Monomial).add budget).add (Monomial.const 1)

theorem originalIndex_le_capacityRole (budget : Monomial) (N : Nat) :
    N ≤ capacityRole budget N := by unfold capacityRole; omega

theorem budget_lt_capacityRole (budget : Monomial) (N : Nat) :
    budget.eval N < capacityRole budget N := by unfold capacityRole; omega

theorem capacityRole_le_roleBudget (budget : Monomial) (N : Nat) :
    capacityRole budget N ≤ (roleBudget budget).eval N := by
  have hN : N ≤ ({coefficient := 1, degree := 1} : Monomial).eval N := by
    simp [Monomial.eval]
  have hfirst := ({coefficient := 1, degree := 1} : Monomial).eval_add budget N
  have hsecond := (({coefficient := 1, degree := 1} : Monomial).add budget).eval_add
    (Monomial.const 1) N
  simp only [Monomial.eval_const] at hsecond
  unfold capacityRole roleBudget
  omega

theorem capacityRole_polynomiallyBounded (budget : Monomial) :
    PolynomiallyBounded (capacityRole budget) :=
  ⟨roleBudget budget, capacityRole_le_roleBudget budget⟩

/-- The coefficient is absorbed only after a stated finite cutoff. -/
theorem monomial_le_pure_power (budget : Monomial) (N : Nat)
    (hN : 1≤N) (hcoefficient : budget.coefficient*2^budget.degree ≤ N) :
    budget.eval N ≤ N^(budget.degree+1) := by
  have hbase : N+1 ≤ 2*N := by omega
  calc
    budget.eval N ≤ budget.coefficient*(2*N)^budget.degree :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ = (budget.coefficient*2^budget.degree)*N^budget.degree := by
      rw [mul_pow]; ring
    _ ≤ N*N^budget.degree := Nat.mul_le_mul_right _ hcoefficient
    _ = N^(budget.degree+1) := by rw [pow_succ]; ring

/-- The exact condition used by actual-role coverage follows for this explicit
next-stage role, while the source stage and all earlier budgets stay fixed. -/
theorem capacityRole_actualRole_bounds (budget : Monomial) :
    ∃ D cutoff : Nat, 1≤D ∧ ∀ N, cutoff≤N →
      N≤capacityRole budget N ∧ capacityRole budget N≤N^D := by
  let q := roleBudget budget
  refine ⟨q.degree+1, max 1 (q.coefficient*2^q.degree), by omega, ?_⟩
  intro N hN
  exact ⟨originalIndex_le_capacityRole budget N,
    (capacityRole_le_roleBudget budget N).trans
      (monomial_le_pure_power q N ((le_max_left _ _).trans hN)
        ((le_max_right _ _).trans hN))⟩

/-- One earlier whole-family envelope admits every component at the new role;
the role is chosen before the component index or its runtime data. -/
theorem all_capacities_fit {I : Type*} (budget : Monomial)
    (capacity : I → Nat → Nat) (hbudget : ∀ i N, capacity i N ≤ budget.eval N) :
    ∀ N i, capacity i N < capacityRole budget N := by
  intro N i
  exact (hbudget i N).trans_lt (budget_lt_capacityRole budget N)

end NuSeal.RoleCapacityBudgets

#print axioms NuSeal.RoleCapacityBudgets.capacityRole
#print axioms NuSeal.RoleCapacityBudgets.roleBudget
#print axioms NuSeal.RoleCapacityBudgets.originalIndex_le_capacityRole
#print axioms NuSeal.RoleCapacityBudgets.budget_lt_capacityRole
#print axioms NuSeal.RoleCapacityBudgets.capacityRole_le_roleBudget
#print axioms NuSeal.RoleCapacityBudgets.capacityRole_polynomiallyBounded
#print axioms NuSeal.RoleCapacityBudgets.monomial_le_pure_power
#print axioms NuSeal.RoleCapacityBudgets.capacityRole_actualRole_bounds
#print axioms NuSeal.RoleCapacityBudgets.all_capacities_fit
