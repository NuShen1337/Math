import Statement.Inverse.JointCosts.ProfileData

/-! # Two subadditive integer defects with the same first full order -/

noncomputable section
namespace BoundaryDomains.Joint

open Real

theorem minimum_without_period :
    let f := fun n : ℕ => n%2
    let g := fun n : ℕ => if n=1 then 1 else 0
    f 0 = 0 ∧ g 0 = 0 ∧
    (∀ n m, f (n+m) ≤ f n + f m) ∧ (∀ n m, g (n+m) ≤ g n + g m) ∧
    IsLeast {d | 0 < d ∧ f d = 0} 2 ∧ IsLeast {d | 0 < d ∧ g d = 0} 2 ∧
    LeastPeriod f 2 ∧ LeastPeriod g 1 ∧ f 3 ≠ 0 ∧ g 3 = 0 := by
  dsimp only
  refine ⟨rfl,rfl,?_,?_,⟨⟨by decide,rfl⟩,?_⟩,⟨⟨by decide,rfl⟩,?_⟩,?_,?_,by decide,rfl⟩
  · intro n m
    omega
  · intro n m
    split_ifs <;> omega
  · rintro d ⟨h₁,h₂⟩
    omega
  · rintro d ⟨h₁,h₂⟩
    split_ifs at h₂
    omega
  · refine ⟨by decide,⟨0,fun n _ => ?_⟩,?_⟩
    · dsimp only
      omega
    rintro p ⟨N,h⟩
    have hp := h N le_rfl
    dsimp only at hp
    omega
  refine ⟨by decide,⟨2,?_⟩,fun p _ => one_dvd p⟩
  intro n hn
  dsimp only
  split_ifs <;> omega

end BoundaryDomains.Joint
