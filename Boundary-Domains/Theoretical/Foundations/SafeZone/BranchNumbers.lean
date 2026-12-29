import Statement.Foundations.SafeZone.ZoneTests
import Theoretical.Foundations.EffectiveGraphs.CountGraph
import Theoretical.Foundations.Busy.BusyInstances

/-! # Explicit bounds on all parameters in a branch decomposition -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem UnitGraph.branch_size (U : UnitGraph) (H : Graph) (k M : ℕ) :
    (U.branch H k M).n = H.n + k * U.graph.n + M := by
  rfl

theorem UnitGraph.zone_bounded (U : UnitGraph) (T : Graph) :
    U.zone T ↔ ∃ h ≤ T.n, ∃ b < 2^(Nat.pair h h), ∃ k ≤ T.n, ∃ M ≤ T.n,
      0 < k ∧ 0 < M ∧ h + k * (U.cap-1) ≤ M ∧
      Nonempty (T.G ≃g (U.branch (fromBits h b) k M).G) := by
  constructor
  · rintro ⟨H,k,M,hk,hM,hb,⟨i⟩⟩
    have he := same_size i
    rw [U.branch_size] at he
    obtain ⟨v⟩ := U.values.2.1
    have hv := Nat.le_mul_of_pos_right k (show 0 < U.graph.n from lt_of_le_of_lt (Nat.zero_le _) v.isLt)
    obtain ⟨b,hm,h⟩ := H.numbered
    refine ⟨H.n,by omega,b,hm,k,by omega,M,by omega,hk,hM,hb,?_⟩
    rw [h]
    exact ⟨i⟩
  · rintro ⟨h,_,b,_,k,_,M,_,hk,hM,hb,hi⟩
    exact ⟨fromBits h b,k,M,hk,hM,hb,hi⟩

end BoundaryDomains.Effective
