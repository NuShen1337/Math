import Paper.Inverse.Phases.GrassTables
import Theoretical.Inverse.TensorPhases.PhaseProduct

/-! # The exact order on the nonzero vector orbits via copies of the line action -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

theorem single_period [Fact p.Prime] (hc : Nat.Coprime p m) (hm : 0 < m) :
    available p m (phaseOrder p m) := by
  rw [lines_to_period hc hm]
  intro ξ hξ
  exact (all_subspaces hc hm (Nat.coprime_one_right _) (by omega) ξ hξ).repeat
    (period_copies hc hm)

theorem product_periods [Fact p.Prime] {I : Type} (s : Finset I) (u : I → ℕ)
    (hc : Set.Pairwise (s : Set I) (fun i j => Nat.Coprime (u i) (u j)))
    (hp : ∀ i ∈ s, Nat.Coprime p (u i)) (hu : ∀ i ∈ s, 0 < u i) :
    available p (∏ i ∈ s, u i) (∏ i ∈ s, phaseOrder p (u i)) := by
  exact available_prod s u (fun i => phaseOrder p (u i)) hc
    (fun i hi => single_period (hp i hi) (hu i hi))

theorem prime_product [Fact p.Prime] (s : Finset ℕ)
    (hs : ∀ m ∈ s, m.Prime ∧ m ≠ p) :
    available p (∏ m ∈ s, m) (∏ m ∈ s, phaseOrder p m) := by
  refine product_periods s id ?_ ?_ (fun i hi => (hs i hi).1.pos)
  · exact fun i hi j hj hij => (Nat.coprime_primes (hs i hi).1 (hs j hj).1).mpr hij
  · exact fun i hi => (Nat.coprime_primes (Fact.out (p := p.Prime)) (hs i hi).1).mpr
      (hs i hi).2.symm

end BoundaryDomains.Phase
