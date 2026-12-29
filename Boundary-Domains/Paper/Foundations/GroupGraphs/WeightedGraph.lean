import Paper.Foundations.GroupGraphs.MainGraph
import Paper.Foundations.GroupProgram.UnitPrice

/-! # Volume I, Proposition 25.1 for the actual weighted list -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

open Compiler

theorem cap_here {W : Type} [Fintype W] {H : SimpleGraph W} {q : ℝ}
    (h : ∀ d, 0 < d → optimum .complex H.Adj (11*d) 0 ≤ q)
    (hd : 0 < d) : optimum .complex H.Adj d 0 ≤ q := by
  exact (optimum_multiple .complex H.Adj le_rfl hd (m := 11*d)
    (by positivity) (dvd_mul_left _ _)).trans (h d hd)

theorem weighted_graph :
    ∃ p : Test unitCopies 2 718 → Row (Register 2 718), ∃ H : SimpleGraph (GlobalGraph p),
      Fintype.card (GlobalGraph p) = 11*globalQuota p ∧
      (∀ d, 0 < d → optimum .complex H.Adj (11*d) 0 = (globalQuota p:ℝ)-1) ∧
      (∀ d, 0 < d → optimum .complex H.Adj d 0 ≤ (globalQuota p:ℝ)-1) ∧
      (∀ t, 0 < t → t ≤ 1/2^27 → IsGreatest (spectrum .complex H.Adj t) (globalQuota p:ℝ)) := by
  obtain ⟨p,H,hs,hp,hz⟩ := main_graph unitCopies 2
  have he (d : ℕ) (hd : 0 < d) : optimum .complex H.Adj (11*d) 0 = (globalQuota p:ℝ)-1 := by
    rw [← (hp d hd).trans (unit_price hd),sub_sub_cancel]
  exact ⟨p,H,hs,he,fun _ hd => cap_here (fun d hd => (he d hd).le) hd,hz .complex⟩

end BoundaryDomains.RootTable
