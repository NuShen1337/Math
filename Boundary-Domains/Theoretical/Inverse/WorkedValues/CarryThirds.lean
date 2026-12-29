import Theoretical.Inverse.Matchings.MatchCarry

/-! # Three-site checks at the common scalar value seven thirds -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix

theorem path_thirds :
    remainder (1/3) 0 = 0 ∧ remainder (1/3) 1 = 1/3 ∧
    remainder (1/3) 2 = 2/3 ∧ remainder (1/3) 3 = 0 ∧
    (∀ i : Fin 3, (1/3:ℚ) - (remainder (1/3) (i.val+1) - remainder (1/3) i.val) =
      if i.val = 2 then 1 else 0) ∧
    (∀ i : Fin 3, (2:ℚ)+remainder (1/3) (i.val+1)-remainder (1/3) i.val =
      if i.val = 2 then 4/3 else 7/3) ∧
    ∃ Y : Fin 5 → SiteMatrix 3, (∀ i, (Y i)ᵀ = Y i ∧ Y i * Y i = Y i) ∧
      ∑ i, Y i = (7/3:ℚ) • (1 : SiteMatrix 3) := by
  have h0 : remainder (1/3) 0 = 0 := by simp [remainder]
  have h1 : remainder (1/3) 1 = 1/3 := by
    rw [remainder, Nat.cast_one, one_mul, Int.fract_eq_self]
    norm_num
  have h2 : remainder (1/3) 2 = 2/3 := by
    rw [remainder,show (↑(2:ℕ):ℚ)*(1/3) = 2/3 by norm_num, Int.fract_eq_self]
    norm_num
  have h3 : remainder (1/3) 3 = 0 := by
    rw [remainder,show (↑(3:ℕ):ℚ)*(1/3) = 1 by norm_num]
    simp
  refine ⟨h0,h1,h2,h3,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [h0,h1,h2,h3]
  · intro i
    fin_cases i <;> norm_num [h0,h1,h2,h3]
  rw [show (7/3:ℚ) = 2+1/3 by norm_num]
  exact five_sites (by exact ⟨1,by norm_num⟩) (by norm_num) (by norm_num)

end BoundaryDomains.Program
