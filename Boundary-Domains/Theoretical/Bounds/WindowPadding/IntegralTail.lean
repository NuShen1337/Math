import Theoretical.Bounds.WindowPadding.IntegralRepeat

/-! # An exact order witness retains a fixed denominator under zero padding -/

noncomputable section
namespace BoundaryDomains.Bounds.WindowPadding

open Matrix GridCost
open scoped ENat

variable {V : Type*} {E : V → V → Prop} {z : ℝ} {d m b c B D k r : ℕ}
  {P : Table V m} {Q : Table V r}

variable [Fintype V]

theorem exact_block (hp : Fits .rational E z P) (hq : Fits .rational E z Q)
    (hb : Clears b P) (hc : Clears c Q) (k : ℕ) :
    ∃ T : Table V (m*k+r), Fits .rational E z T ∧ Clears (Nat.lcm b c) T ∧
      totalRank T = totalRank P*k + totalRank Q := by
  refine ⟨_,(hp.amplified k).directSum hq,clear_lcm hb hc k,?_⟩
  simp only [totalRank,fun v => diagonalPair_rank ((hp.amplified k).proj v) (hq.proj v),
    fun v => amplify_rank k (hp.proj v),Finset.sum_add_distrib,Finset.sum_mul]

theorem zero_padded (hp : Fits .rational E z P) (hb : Clears b P) (hz : 0 ≤ z)
    (hm : 0 < m) (hd : 0 < d) (he : m*k+r = d) :
    ∃ T : Table V d, Fits .rational E z T ∧ Clears b T ∧
      (d:ℝ)*score T = m*(k:ℝ)*score P := by
  subst d
  obtain ⟨T,ht,hc,hr⟩ := exact_block hp (fits_zero .rational E r hz) hb
    (zero_clears V r hb.1) k
  rw [Nat.lcm_self] at hc
  refine ⟨T,ht,hc,?_⟩
  have h₀ : totalRank (fun _ : V => (0 : Square r)) = 0 := by simp [totalRank]
  rw [score,score,hr,h₀,add_zero,mul_div_cancel₀ _ (by positivity)]
  push_cast
  field_simp

end BoundaryDomains.Bounds.WindowPadding
