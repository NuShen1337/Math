import Theoretical.Inverse.AlgebraicInput.OrientationSearch
import Theoretical.Inverse.AlgebraicInput.Brackets
import Theoretical.Inverse.Shared.ShiftCost
import Theoretical.Inverse.AlgebraicInput.ShiftIsolation

/-! # Termination for every isolating interval, including multiple roots -/

noncomputable section
namespace BoundaryDomains.Isolator

open Filter Topology Polynomial

variable {A : Data} {c : Test} {x y z : ℝ} {m k : ℕ}

theorem search_terminates (hx : Defines A x) (h₀ : 0 ≤ x) : Terminates (bracket A) := by
  have hi := bracket_interior hx
  rcases h₀.eq_or_lt with he|hp
  · exact Or.inl ((zero_iff hi).mpr he.symm)
  obtain ⟨m,k,hm,hl,hr,ha⟩ := Program.algebraic_shift hp (represented_algebraic hi)
  obtain ⟨c,hc⟩ := certificate_exists (k := k) hi hm rfl hl hr ha
  obtain ⟨n,hn⟩ := candidate_surjective c
  exact Or.inr ⟨n,by rwa [hn]⟩

theorem search_zero (hx : Interior A x) (h : Terminates A) :
    search A h = none ↔ x = 0 := by
  rw [search,← zero_iff hx]
  split <;> simp_all

theorem search_certified (h : Terminates A) (hc : search A h = some c) :
    accepts A c = true := by
  unfold search at hc
  split at hc
  · contradiction
  · rename_i hz
    rw [← Option.some.inj hc]
    exact Nat.find_spec (h.resolve_left hz)

theorem search_spec (hx : Interior A x) (h : Terminates A)
    (hc : search A h = some c) :
    0 < c.m ∧ Program.Isolates (interval c) (c.m*x-c.k) ∧
      2 ≤ c.m*x-c.k ∧ c.m*x-c.k < 3 :=
  test_isolates hx.toDefines (search_certified h hc)

end BoundaryDomains.Isolator
