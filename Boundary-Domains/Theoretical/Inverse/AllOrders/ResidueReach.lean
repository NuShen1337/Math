import Statement.Inverse.AllOrders.ResidueData

/-! # Orders attainable with a bounded number of additions -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology Real RootTable Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n a B k d : ℕ} {D : Set ℕ} {t : ℝ}

variable [NeZero a]

theorem reached_iff (r : ZMod a) :
    r ∈ reached D a B k ↔ ∃ d ∈ D, d ≤ k*B ∧ (d:ZMod a) = r := by
  simp [reached]

theorem reached_zero (h : 0 ∈ D) : (0 : ZMod a) ∈ reached D a B k := by
  exact (reached_iff _).mpr ⟨0,h,Nat.zero_le _,Nat.cast_zero⟩

theorem reached_mono (h : m ≤ n) : reached D a B m ⊆ reached D a B n := by
  intro r hr
  obtain ⟨d,hd,hw,hc⟩ := (reached_iff r).mp hr
  exact (reached_iff _).mpr ⟨d,hd,hw.trans (Nat.mul_le_mul_right _ h),hc⟩

theorem reached_next (ha : ∀ x ∈ D, ∀ y ∈ D, x+y ∈ D)
    (hd : d ∈ D) (hb : d ≤ B) {r : ZMod a} (hr : r ∈ reached D a B k) :
    r+d ∈ reached D a B (k+1) := by
  obtain ⟨v,hv,hw,rfl⟩ := (reached_iff r).mp hr
  refine (reached_iff _).mpr ⟨v+d,ha v hv d hd,?_,Nat.cast_add _ _⟩
  rw [Nat.add_mul,one_mul]
  exact Nat.add_le_add hw hb

end BoundaryDomains.Phase
