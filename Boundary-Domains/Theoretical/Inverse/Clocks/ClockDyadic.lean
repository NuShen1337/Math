import Theoretical.Inverse.Clocks.ClockPair
import Theoretical.Inverse.Clocks.ClockSpectrum

/-! # Dyadic extraction from the ordered lists, including orders between powers of two -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Ordered
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d p q : ℕ} {x y a b c γ : ℝ} {A R H Y Z : Square d}

theorem dyadic_path (hd : 0 < d) (y f : Fin d → ℝ) {t C : ℝ}
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (hf : ∀ i, y i - C * (y i)^γ ≤ f i ∧ f i ≤ y i - b * (y i)^γ)
    (h : ∀ i, twiceList y i ≤ fillOnes f i + t ∧ fillOnes f i ≤ twiceList y i + t) :
    let l := Nat.log 2 d
    ∃ r : ℕ → ℝ, 1-t ≤ r 0 ∧ b*(r l)^γ ≤ t ∧
      (∀ j, 0 ≤ r j ∧ r j ≤ 1) ∧
      ∀ j < l, r j - C * (r j)^γ - t ≤ r (j+1) := by
  let l := Nat.log 2 d
  have hlow : 2^l ≤ d := Nat.pow_log_le_self 2 hd.ne'
  have hhigh : d < 2^l*2 := by
    simpa only [l,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  have hpos (j : ℕ) : 0 < 2^(l-j) := by positivity
  have hcap (j : ℕ) : 2^(l-j) ≤ d :=
    le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le l j)) hlow
  let k (j : ℕ) : Fin d := ⟨2^(l-j) - 1, by have := hcap j; omega⟩
  refine ⟨fun j => y (k j),?_,?_,fun _ => hy _,?_⟩
  · let i : Fin (d+d) := ⟨2^l*2-1,by omega⟩
    have he := (h i).2
    have hi : ¬i.val < d := by dsimp [i]; omega
    rw [fillOnes,dite_eq_right hi,twiceList] at he
    have hk : (⟨i.val/2,by omega⟩ : Fin d) = k 0 := by
      ext
      dsimp [i,k]
      omega
    rw [hk] at he
    linarith
  · let i : Fin (d+d) := ⟨0,by omega⟩
    have he := (h i).1
    have hi : i.val < d := hd
    rw [fillOnes,dite_eq_left hi,twiceList] at he
    have hk : k l = ⟨0,hd⟩ := by simp [k]
    have he' : y ⟨0,hd⟩ ≤ f ⟨0,hd⟩ + t := by simpa [i] using he
    change b*(y (k l))^γ ≤ t
    rw [hk]
    linarith only [he',(hf ⟨0,hd⟩).2]
  · intro j hj
    change j < l at hj
    let i : Fin (d+d) := ⟨(k j).val,by omega⟩
    have he := (h i).2
    have hi : i.val < d := (k j).isLt
    rw [fillOnes,dite_eq_left hi,twiceList] at he
    have hk : (⟨i.val/2,by omega⟩ : Fin d) = k (j+1) := by
      ext
      have hpow : 2^(l-j) = 2^(l-(j+1))*2 := by
        rw [← pow_succ,show l-(j+1)+1 = l-j from by omega]
      dsimp [i,k]
      have := hpos (j+1)
      omega
    rw [hk] at he
    exact sub_le_iff_le_add.mpr ((hf (k j)).1.trans he)

end BoundaryDomains.Clock
