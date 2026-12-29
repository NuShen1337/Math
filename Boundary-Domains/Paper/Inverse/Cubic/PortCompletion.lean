import Theoretical.Inverse.Port.PortTable
import Theoretical.Foundations.Packing.CyclePlane

/-! # A finite one-port completion with a common cap at small windows -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {F : Coeff} {z t τ : ℝ} {P Q R A B C T U X Y : Square d}

theorem port_completion (hr : 3 ≤ r) :
    ∃ M : Pairs (portSize r), (withPairs M).Connected ∧
      (r:ℕ∞) ≤ (withPairs M).egirth ∧
      (∀ x, (withPairs M).degree x = if x = port (portSize r) then 2 else 3) ∧
      0 < Cycle.jump (portSize r) ∧
      (∀ (F : Coeff) (d : ℕ), ∃ P : Table (Site (portSize r)) d,
        Fits F (withPairs M).Adj 0 P ∧ P (port (portSize r)) = 0 ∧
          totalRank P = portSize r * d) ∧
      ∀ {F : Coeff} {d : ℕ} {z : ℝ} {P : Table (Site (portSize r)) d},
        Fits F (withPairs M).Adj z P → z < Cycle.jump (portSize r) →
          totalRank P ≤ portSize r * d := by
  obtain ⟨M,h,hc⟩ := covered_ring hr
  have hn : 0 < portSize r := by unfold portSize; omega
  exact ⟨M,(chain_connected _).mono (chain_le M),h.girth,fill_degree h hn hc,
    Cycle.jump_positive _,fun F d => ⟨_,port_assignment M F d le_rfl⟩,port_cap hn⟩

end BoundaryDomains.Cubic
