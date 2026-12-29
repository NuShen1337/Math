import Statement.Inverse.Neutral.TrajectoryData

/-! # The common orders of the two illustrative divisibility tests -/

noncomputable section
namespace BoundaryDomains.Joint

open Nat

theorem four_and_six :
    (¬ (4:ℕ) ∣ 6) ∧ (¬ (4:ℕ) ∣ 10) ∧ (¬ (6:ℕ) ∣ 10) ∧
    (∀ d : ℕ, (4 ∣ d ∧ 6 ∣ d) ↔ 12 ∣ d) ∧
    IsLeast {d : ℕ | 0 < d ∧ 4 ∣ d ∧ 6 ∣ d} 12 ∧
    IsLeast {d : ℕ | 12 < d ∧ 4 ∣ d ∧ 6 ∣ d} 24 := by
  refine ⟨by decide,by decide,by decide,fun d => ?_,⟨by exact ⟨by decide,by decide,by decide⟩,?_⟩,
    ⟨by exact ⟨by decide,by decide,by decide⟩,?_⟩⟩
  · omega
  · rintro d ⟨h,h₁,h₂⟩
    omega
  rintro d ⟨h,h₁,h₂⟩
  omega

end BoundaryDomains.Joint
