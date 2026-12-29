import Paper.Foundations.PrimeProgram.PrimeLoss
import Paper.Foundations.PrimeProgram.PrimeClock
import Paper.Foundations.PrimePacking.PriceToGap
import Paper.Inverse.Paths.GateSheet

/-! # The entire unit-gap construction for every prime above the square threshold -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p d : ℕ}

open Compiler Short

theorem arbitrary_prime_program (p : ℕ) [Fact p.Prime] (hb : 46080^2 < p) :
    let L := primeList p
    (∀ d, 0 < d → price .complex L d 0 = 1) ∧
    (∀ t, 0 < t → ∃ d, 0 < d ∧ ∃ X : BoundaryDomains.Table (PrimeKey p) d,
      Feasible .complex X ∧ ∀ i, ‖eval X (L i)‖ ≤ t) ∧
    ∃ R : Fin (rows L).length → Row (Wires L),
    (∀ i, ∀ {m} (Y : BoundaryDomains.Table (Wires L) m),
      (R i).value Y = eval Y (shorten L i)) ∧
    let H := undirected _ (global_irrefl R)
    let B := globalQuota R
    let G := graphJoin H (⊥ : SimpleGraph (Fin (B-1)))
    3 ≤ B ∧ G.Connected ∧ Fintype.card (GlobalGraph R ⊕ Fin (B-1)) = 12*B-1 ∧
    ∀ F, (∀ d, 0 < d → optimum F G.Adj d 0 = (B:ℝ)-1) ∧
      (∀ t, 0 < t → t ≤ 1/2^28 → IsGreatest (spectrum F G.Adj t) (B:ℝ)) ∧
      strict F G.Adj = (B:ℝ)-1 ∧ soft F G.Adj = (B:ℝ) := by
  intro L
  obtain ⟨R,hr⟩ := short_rows L
  exact ⟨fun _ hd => prime_exact_price hb hd,fun _ ht => prime_small p ht,R,hr,
    unit_program_join L (fun _ hd => prime_exact_price hb hd)
      (fun _ ht => prime_small p ht) R hr⟩

end BoundaryDomains.RootTable
