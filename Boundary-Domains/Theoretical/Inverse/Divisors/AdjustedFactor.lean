import Theoretical.Inverse.Divisors.GeometricUnit
import Theoretical.Inverse.Divisors.AdjustedProduct

/-! # Two possible step sizes for removing the vanishing factors -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset
open scoped Classical

variable {p m n k q l r s a b i : ℕ}

theorem interior_nonzero (hs : 0 < s) (hi : 0 < i) (hik : i < k)
    (hk : k = s ∨ k = s*l) (hn : k ∣ n) (hin : i ≤ n) (hd : s ∣ i) :
    ¬ l ∣ (n-i)/s := by
  rcases hk with rfl|rfl
  · exact False.elim ((Nat.le_of_dvd hi hd).not_gt hik)
  · have ha := Nat.dvd_sub (dvd_trans (dvd_mul_right s l) hn) hd
    rw [Nat.dvd_div_iff_mul_dvd ha,Nat.dvd_sub_iff_right hin hn]
    exact fun he => (Nat.le_of_dvd hi he).not_gt hik

theorem adjusted_factor (hq : 1 < q) (hs : 0 < period q l) (hk : 0 < k)
    (h₁ : k = period q l ∨ k = period q l*l) (h₂ : k ∣ n)
    (h₃ : ¬ l ∣ n/k) (h₄ : k ≤ n) (hi : i < k) :
    ∃ c x y : ℕ, 0 < c ∧ q^(n-i)-1 = c*x ∧ q^(k-i)-1 = c*y ∧ ¬ l ∣ x := by
  have hd : period q l ∣ k := by
    rcases h₁ with h|h
    · exact h.symm ▸ dvd_refl _
    · rw [h]; exact dvd_mul_right _ _
  have hn := hd.trans h₂
  have he := hi.le.trans h₄
  rcases Nat.eq_zero_or_pos i with rfl|h
  · rw [Nat.sub_zero,Nat.sub_zero]
    exact common_factor hq hk hd h₂ (dvd_refl _) h₃
  by_cases hu : period q l ∣ i
  · exact common_factor hq hs (dvd_refl _) (Nat.dvd_sub hn hu) (Nat.dvd_sub hd hu)
      (interior_nonzero hs h hi h₁ h₂ he hu)
  · refine ⟨1,_,_,one_pos,(one_mul _).symm,(one_mul _).symm,?_⟩
    rw [residue_iff hq,Nat.dvd_sub_iff_right he hn]
    exact hu

theorem adjusted_test (hl : l.Prime) (hq : 1 < q) (hs : 0 < period q l) (hk : 0 < k)
    (h₁ : k = period q l ∨ k = period q l*l) (h₂ : k ∣ n)
    (h₃ : ¬ l ∣ n/k) (h₄ : k ≤ n) (he : reduced q n k = b * reduced q k k) :
    ¬ l ∣ b := by
  exact product_nondvd hl (fun _ hi => adjusted_factor hq hs hk h₁ h₂ h₃ h₄ hi) he

end BoundaryDomains.Phase
