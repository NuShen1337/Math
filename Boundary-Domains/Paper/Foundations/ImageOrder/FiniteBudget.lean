import Paper.Foundations.ImageOrder.WindowProgram
import Paper.Foundations.GroupGraphs.SpecifiedUnit

/-! # A common realization at the stated physical order before and after realification -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms RankCost Program Short Compiler Filter Topology Real
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d j : ℕ} {t : ℝ}

theorem measured_rows (p : Test unitCopies 2 718 → Row (Register 2 718))
    (hp : ∀ i, ∀ {m : ℕ} (X : BoundaryDomains.Table (Register 2 718) m),
      (p i).value X = eval X (mainTests unitCopies 2 i))
    (hj : 0 < j) (ht : 0 < t) (hm : 20*π/t < (↑(Order^j-1 : ℕ) : ℝ)) :
    let H := undirected _ (global_irrefl p)
    let B := globalQuota p
    let G := graphJoin H (⊥ : SimpleGraph (Fin (B-1)))
    ∃ d, 0 < d ∧ RegularOrder j d ∧ Reaches .complex G.Adj (t/2) B (11*d) ∧
      ∀ F, Reaches F G.Adj t B (2*(11*d)) := by
  obtain ⟨d,hd,hr,X,hx,he⟩ := regular_residuals unitCopies 2 j hj ht hm
  obtain ⟨P,hP,hs⟩ := (short_equations_on p unitProgram hp).2.2 d hd (t/2) (by positivity)
    X hx (fun i => (he i).le)
  let B := globalQuota p
  let G := graphJoin (undirected _ (global_irrefl p)) (⊥ : SimpleGraph (Fin (B-1)))
  have h : Reaches .complex G.Adj (t/2) B (11*d) := by
    refine ⟨by positivity,_,join_zero_right _ hP (by positivity),?_⟩
    rw [padded_left]
    exact hs.ge
  refine ⟨d,hd,hr,h,fun F => ?_⟩
  rw [two_mul]
  exact (h.realify.rational_of_real (show t/2 < t by linarith)).enlarge_rational F

end BoundaryDomains.RootTable
