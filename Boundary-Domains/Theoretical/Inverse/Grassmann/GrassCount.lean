import Theoretical.Inverse.Grassmann.FrameCount
import Theoretical.Inverse.Grassmann.GrassFactors
import Theoretical.Inverse.Phases.FinitePeriods
import Theoretical.Inverse.Phases.PeriodClock

/-! # The number and size of the subspace orbits -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

open Module

variable [Fintype K]

theorem count_planes (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [Finite E] (hk : k ≤ finrank K E) :
    Nat.card (Plane K E k) = gaussian (Nat.card K) (finrank K E) k := by
  have hq : 1 < Nat.card K := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  exact read_gaussian hq hk (columns_count hk)

theorem grass_count (K : Type) [Field K] [Fintype K] (hk : k ≤ n) :
    grass K n k = gaussian (Nat.card K) n k := by
  simpa only [grass,finrank_pi,Fintype.card_fin] using
    count_planes (Fin n → K) (K:=K) (k:=k) (by simpa)

theorem field_factors (K : Type) [Field K] [Fintype K] (hk : k ≤ n) :
    reduced (Nat.card K) n k = gaussian (Nat.card K) n k * reduced (Nat.card K) k k := by
  have hq : 1 < Nat.card K := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  rw [← grass_count K hk]
  have hh := columns_count (K:=K) (E:=Fin n → K) (k:=k) (by simpa)
  rw [finrank_pi,Fintype.card_fin] at hh
  exact cancel_columns hq hk hh

theorem short_factors [Fact p.Prime] (hc : Nat.Coprime p m) (hm : 0 < m)
    (hk : k ≤ 6*m) :
    reduced (size p m) (6*m) k = planeOrder p m k * reduced (size p m) k k := by
  obtain ⟨K,hK,hf,_,hq,_⟩ := short_field hc hm
  simpa only [hq,planeOrder] using field_factors K hk

theorem space_size (w : Kˣ) (hw : orderOf w = m) (hq : Nat.card K = size p m)
    (hk : k ≤ 6*m) :
    Nat.card (Plane K (Positions w → K) k) = planeOrder p m k := by
  have hd : finrank K (Positions w → K) = 6*m := by rw [finrank_pi,position_count,hw]
  rw [count_planes _ (hk.trans_eq hd.symm),hq,hd]
  rfl

end BoundaryDomains.Phase
