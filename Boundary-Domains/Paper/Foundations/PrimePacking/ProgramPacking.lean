import Theoretical.Foundations.PrimePacking.ShortResiduals
import Theoretical.Inverse.Shortening.ShortPrice
import Paper.Inverse.Recovery.BothDirections
import Paper.Foundations.GroupGraphs.WeightedGraph

/-! # A single set of rows recovers a unit rank loss and every positive margin -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p d : ℕ}

open Compiler Short

variable {J V : Type} [Fintype J] [Fintype V]

theorem unit_program_packing (L : J → Expr V)
    (he : ∀ d, 0 < d → price .complex L d 0 = 1)
    (hw : ∀ t, 0 < t → ∃ d, 0 < d ∧ ∃ X : BoundaryDomains.Table V d,
      Feasible .complex X ∧ ∀ i, ‖eval X (L i)‖ ≤ t)
    (R : Fin (rows L).length → Row (Wires L))
    (hr : ∀ i, ∀ {m} (Y : BoundaryDomains.Table (Wires L) m),
      (R i).value Y = eval Y (shorten L i)) :
    let H := undirected _ (global_irrefl R)
    let B := globalQuota R
    (∀ d, 0 < d → optimum .complex H.Adj (11*d) 0 = (B:ℝ)-1) ∧
    (∀ d, 0 < d → optimum .complex H.Adj d 0 ≤ (B:ℝ)-1) ∧
    (∀ t, 0 < t → t ≤ 1/2^27 → IsGreatest (spectrum .complex H.Adj t) (B:ℝ)) := by
  intro H B
  obtain ⟨hs,hc,hf⟩ := short_equations_on R (shorten L) hr
  have hp (d : ℕ) (hd : 0 < d) : optimum .complex H.Adj (11*d) 0 = (B:ℝ)-1 := by
    have h : (B:ℝ) - optimum .complex H.Adj (11*d) 0 = 1 :=
      (hs d hd).trans ((Short.strict_price L d).trans (he d hd))
    rw [← h,sub_sub_cancel]
  refine ⟨hp,fun _ hd => cap_here (fun _ hm => (hp _ hm).le) hd,full_window hc ?_ .complex⟩
  intro t ht
  obtain ⟨m,hm,Y,hy,hu⟩ := short_residuals L hw ht
  obtain ⟨P,hP,hq⟩ := hf m hm t ht.le Y hy hu
  exact ⟨11*m,by positivity,P,hP,hq.ge⟩

end BoundaryDomains.RootTable
