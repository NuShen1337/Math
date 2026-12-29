import Theoretical.Inverse.Allocation.MapRanges
import Theoretical.Inverse.Allocation.AllocatePair

/-! # Matching the smaller rank sum, with the two edge systems on opposite coordinates -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem matched_slots [Fintype V] [Fintype W] (hz : 0 ≤ z)
    {P : Table V d} {Q : Table W d} (hp : Fits .complex G z P) (hq : Fits .complex H z Q) :
    ∃ A B : Table (V × W) d, Fits .complex (fiber G W) z A ∧
      Fits .complex (along H V) z B ∧ (∀ p, (A p).rank = (B p).rank) ∧
      totalRank A = min (totalRank P) (totalRank Q) := by
  obtain ⟨M,hm,hn,he⟩ := allocate (fun v => (P v).rank) (fun w => (Q w).rank)
    (n:=min (totalRank P) (totalRank Q)) (min_le_left _ _) (min_le_right _ _)
  obtain ⟨A,ha,hr⟩ := fill_fibers M hp hz hm
  obtain ⟨B,hb,hs⟩ := fill_fibers (fun w v => M v w) hq hz hn
  refine ⟨A,fun p => B p.swap,ha,
    ⟨fun p => hb.proj _,fun _ _ _ => trivial,fun i j h => hb.edge i.swap j.swap h⟩,?_,?_⟩
  · rintro ⟨v,w⟩
    exact (hr v w).trans (hs w v).symm
  · rw [totalRank,Fintype.sum_prod_type]
    simp only [hr,he]

end BoundaryDomains.Minimum
