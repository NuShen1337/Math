import Paper.Foundations.ImageOrder.FiniteBudget
import Theoretical.Foundations.ImageOrder.SizeEstimate

/-! # An explicit order and a uniform logarithmic estimate on the joined unit-gap graph -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms RankCost Program Short Compiler Filter Topology Real
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d j : ℕ} {t : ℝ}

theorem measured_graph :
    ∃ (p : Test unitCopies 2 718 → Row (Register 2 718)) (C : ℝ),
      let H := undirected _ (global_irrefl p)
      let B := globalQuota p
      let G := graphJoin H (⊥ : SimpleGraph (Fin (B-1)))
      0 < C ∧ (∀ F, strict F G.Adj = (B:ℝ)-1 ∧ soft F G.Adj = B) ∧
      ∀ z : ℝ, 0 < z → z ≤ 1/2^28 →
        ∃ j d : ℕ, 0 < j ∧ 20*π/z < (↑(Order^j-1 : ℕ) : ℝ) ∧
          (∀ i < j, (↑(Order^i-1 : ℕ) : ℝ) ≤ 20*π/z) ∧
          RegularOrder j d ∧ d*(Order^j-1) ≤ (Order^j)^(36*(Order^j-1)^2) ∧
          log (↑(11*d:ℕ) : ℝ) ≤ C * (1/z^2 * log (2/z)) ∧
          Reaches .complex G.Adj (z/2) B (11*d) ∧
          ∀ F, Reaches F G.Adj z B (2*(11*d)) := by
  obtain ⟨p,hp⟩ := main_rows unitCopies 2
  let K := (Order:ℝ)*(20*π+1)
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (show 1 ≤ (Order:ℝ) by exact_mod_cast (show 1 ≤ Order by decide))
    (by linarith [Real.pi_pos])
  have hl := Real.log_nonneg hK
  have hk : 0 < K := one_pos.trans_le hK
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₁ : 0 < log 11 := log_pos (by norm_num)
  refine ⟨p,(log 11/log 2 + 36*K^2*(log K/log 2 + 1)),by positivity,?_,?_⟩
  · intro F
    exact ((unit_graph_on p hp).2.2.2.2.2.2.2 F).2.2
  intro z hz hu
  obtain ⟨j,hj,hm,hfirst,hq⟩ := first_extension (p:=Order) (by decide) hz
    (hu.trans (by norm_num))
  obtain ⟨d,hd,hr,hc,hf⟩ := measured_rows p hp hj hz hm
  have hmp : 0 < Order^j-1 := by
    exact_mod_cast (show (0:ℝ) < 20*π/z by positivity).trans hm
  exact ⟨j,d,hj,hm,hfirst,hr,hr.capacity,
    logarithmic_cost hd hmp (Nat.sub_le _ _) hr.capacity hz (hu.trans (by norm_num)) hK hq,
    hc,hf⟩

end BoundaryDomains.RootTable
