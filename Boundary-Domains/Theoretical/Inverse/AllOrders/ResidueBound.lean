import Theoretical.Inverse.AllOrders.ResidueGrowth

/-! # A square bound for the conductor -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology Real RootTable Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n a B k d : ℕ} {D : Set ℕ} {t : ℝ}

theorem bounded_conductor (h0 : 0 ∈ D) (ha : ∀ x ∈ D, ∀ y ∈ D, x+y ∈ D)
    (hg : ∀ l : ℕ, l.Prime → ∃ e ∈ D, 0 < e ∧ e ≤ B ∧ ¬ l ∣ e)
    (hd : B^2 ≤ d) : d ∈ D := by
  obtain ⟨a,haD,ha0,hB,_⟩ := hg 2 Nat.prime_two
  have : NeZero a := ⟨ha0.ne'⟩
  have hh : (d:ZMod a) ∈ reached D a B a := by
    rw [reached_all a h0 ha hg]
    exact mem_univ _
  obtain ⟨r,hr,hv,he⟩ := (reached_iff _).mp hh
  rw [sq] at hd
  have hrd := hv.trans ((Nat.mul_le_mul_right _ hB).trans hd)
  have heq := (ZMod.natCast_eq_natCast_iff r d a).mp he
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hrd).mp heq
  have hp : a*k ∈ D := by
    clear hk
    induction k with
    | zero => simpa only [mul_zero] using h0
    | succ k ih =>
      rw [Nat.mul_succ]
      exact ha _ ih a haD
  rw [← hk] at hp
  simpa only [Nat.add_sub_of_le hrd] using ha r hr _ hp

end BoundaryDomains.Phase
