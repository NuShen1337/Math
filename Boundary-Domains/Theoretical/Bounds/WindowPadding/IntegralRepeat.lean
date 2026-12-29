import Theoretical.Foundations.Tables.DirectSum
import Mathlib.Analysis.Subadditive
import Theoretical.Foundations.Coefficients.Density
import Theoretical.Foundations.Denominators.CommonBudget

/-! # Clearing integers for repetitions and direct sums -/

noncomputable section
namespace BoundaryDomains.Bounds.WindowPadding

open Matrix GridCost
open scoped ENat

variable {V : Type*} {E : V → V → Prop} {z : ℝ} {d m b c B D k r : ℕ}
  {P : Table V m} {Q : Table V r}

theorem zero_clears (V : Type*) (d : ℕ) (hb : 0 < b) : Clears b (fun _ : V => (0 : Square d)) :=
  ⟨hb,fun _ _ _ => ⟨0,by simp⟩⟩

theorem clear_multiple (h : Clears b P) (hc : 0 < c) (he : b ∣ c) : Clears c P := by
  obtain ⟨k,rfl⟩ := he
  refine ⟨hc,fun v i j => ?_⟩
  obtain ⟨a,ha⟩ := h.2 v i j
  refine ⟨(k:ℤ)*a,?_⟩
  push_cast
  rw [← ha]
  ring

theorem clear_repeat (h : Clears b P) (k : ℕ) : Clears b (fun v => amplify k (P v)) := by
  refine ⟨h.1,fun v i j => ?_⟩
  change ∃ a : ℤ, (b:ℂ)*blockDiagonal (fun _ : Fin k => P v)
    (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) = (a:ℂ)
  rw [blockDiagonal_apply]
  split
  · exact h.2 v _ _
  exact ⟨0,by simp⟩

theorem clear_pair (h : Clears b P) (h' : Clears b Q) :
    Clears b (fun v => diagonalPair (P v,Q v)) := by
  refine ⟨h.1,fun v i j => ?_⟩
  change ∃ a : ℤ, (b:ℂ)*fromBlocks (P v) 0 0 (Q v)
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = (a:ℂ)
  rcases finSumFinEquiv.symm i with i|i <;> rcases finSumFinEquiv.symm j with j|j
  · exact h.2 v i j
  · exact ⟨0,by simp⟩
  · exact ⟨0,by simp⟩
  exact h'.2 v i j

theorem clear_lcm (h : Clears b P) (h' : Clears c Q) (k : ℕ) :
    Clears (Nat.lcm b c) (fun v => diagonalPair (amplify k (P v),Q v)) := by
  have hp := Nat.lcm_pos h.1 h'.1
  exact clear_pair (clear_multiple (clear_repeat h k) hp (Nat.dvd_lcm_left _ _))
    (clear_multiple h' hp (Nat.dvd_lcm_right _ _))

theorem pair_denominators :
    (∀ b ∈ ({6,10} : Finset ℕ), b ≤ 10) ∧ Nat.lcm 6 10 = 30 ∧
      ∀ c : ℕ, 0 < c → 6 ∣ c → 10 ∣ c → 10 < c := by
  refine ⟨by simp,by decide,?_⟩
  intro c hc h₁ h₂
  have h := Nat.le_of_dvd hc (Nat.lcm_dvd h₁ h₂)
  exact lt_of_lt_of_le (by decide : 10 < Nat.lcm 6 10) h

end BoundaryDomains.Bounds.WindowPadding
