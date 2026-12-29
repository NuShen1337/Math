import Paper.Inverse.Divisors.PrimeAvoidance
import Paper.Inverse.Phases.GrassTables
import Paper.Inverse.Phases.PhaseTables
import Theoretical.Inverse.TensorPhases.PhaseProduct
import Theoretical.Inverse.PhaseRates.ShortBound
import Theoretical.Inverse.AllOrders.WitnessSum

/-! # Short assignments of orders avoiding any prescribed prime -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology Real RootTable Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n a B k d : ℕ} {D : Set ℕ} {t : ℝ}

theorem coprime_orders :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l : ℕ, l.Prime →
      ∃ d ∈ zeroOrders .complex unitProgram t,
        0 < d ∧ d ≤ budget Order (cutoff t) ∧ ¬ l ∣ d := by
  have : Fact Order.Prime := ⟨Forms.characteristic_prime⟩
  filter_upwards [scaled_error Order] with t ht
  intro l hl
  obtain ⟨D,hD,hex⟩ := prime_avoidance Order hl
  let s := pool Order (cutoff t) \ D
  have hs : s ⊆ pool Order (cutoff t) := sdiff_subset
  have ha : ∀ m ∈ s, ∃ k : ℕ, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6) ∧
      ¬ l ∣ planeOrder Order m k := by
    intro m hm
    obtain ⟨_,hp,hu,he⟩ := pool_spec.mp (hs hm)
    exact hex m hp hu he (mem_sdiff.mp hm).2
  choose! k hk using ha
  let f m := planeOrder Order m (k m)
  have hf : ∀ m ∈ s, available Order m (f m) ∧ f m ≤ size Order m ^ (36*m) := by
    intro m hm
    obtain ⟨_,hp,hu,he⟩ := pool_spec.mp (hs hm)
    obtain ⟨hi,hj,_⟩ := grass_tables hp hu he (hk m hm).1
    exact ⟨hi,hj⟩
  have hc : Set.Pairwise (s : Set ℕ) Nat.Coprime := by
    exact fun i hi j hj hij => (Nat.coprime_primes (pool_spec.mp (hs hi)).2.1
      (pool_spec.mp (hs hj)).2.1).mpr hij
  have hav := available_prod s id f hc (fun i hi => (hf i hi).1)
  obtain ⟨hd,X,hX,he⟩ := available_assignment (remaining_positive Order (cutoff t) D)
    hav unitCopies 2
  refine ⟨_,⟨X,hX,fun j => (he j).trans (ht D hD)⟩,hd,
    within_budget s hs f (fun i hi => (hf i hi).2),?_⟩
  exact hl.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i hi =>
    hl.coprime_iff_not_dvd.mpr (hk i hi).2)

end BoundaryDomains.Phase
