import Paper.Inverse.Continuity.LightModels
import Paper.Inverse.GraphScore.SquarePrice

/-! # Both estimates at a common minimizer on the first simple graph -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader Program Short
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {J V : Type} [Fintype J]

theorem light_joint [Fintype V] (f : J → Expr V) :
    ∃ p : Fin (rows f).length → Row (Wires f), ∃ H : SimpleGraph (Light p),
      (∀ j, ∀ {d : ℕ} (X : Table (Wires f) d), (p j).value X = eval X (shorten f j)) ∧
      Fintype.card (Light p) = 11 * amount p ∧ amount p ≤ 3161 * (rows f).length ∧
      (∀ F d z, optimum F H.Adj d z = optimum F (lightGraph p) d z) ∧
      (strict .complex H.Adj = amount p ↔ Nonempty (RankModel .complex f)) ∧
      (soft .complex H.Adj = amount p ↔ Nonempty (HSModel .complex f)) ∧
      ∀ m, 0 < m →
        price .complex f m 0 / 2^200 ≤ (amount p:ℝ) - optimum .complex H.Adj (11*m) 0 ∧
        (amount p:ℝ) - optimum .complex H.Adj (11*m) 0 ≤ price .complex f m 0 / 11 ∧
        ∃ Y : Table (Wires f) m, Feasible .complex Y ∧
          (∀ X : Table (Wires f) m, Feasible .complex X →
            ∑ j, hsSquare (eval Y (shorten f j)) ≤ ∑ j, hsSquare (eval X (shorten f j))) ∧
          (∀ z : ℝ, 0 < z → (amount p:ℝ) - optimum .complex H.Adj (11*m) z ≤
            (∑ j, hsSquare (eval Y (shorten f j))) / (11*z^2)) ∧
          ∀ z : ℝ, 0 ≤ z → z ≤ 1/40 → (∑ j, hsSquare (eval Y (shorten f j))) ≤
            (2:ℝ)^200 * (((rows f).length:ℝ)*z^2 +
              ((amount p:ℝ) - optimum .complex H.Adj (11*m) z)) := by
  obtain ⟨p,hp,hsize,hcount,hd⟩ := direct_construction f
  obtain ⟨H,he⟩ := light_simple p
  obtain ⟨ha,hb⟩ := same_endpoints (he .complex)
  refine ⟨p,H,hp,hsize,hcount,he,?_,?_,fun m hm => ?_⟩
  · rw [ha,light_strict p (shorten f) hp,same_rank]
  · rw [hb,light_soft p (shorten f) hp,same_hs]
  · obtain ⟨hz,hf,_⟩ := hd m hm
    obtain ⟨Y,hY,hmin,hr⟩ := light_minimum p (shorten f) (fun j => hp j) hm
    rw [← strict_price f,he]
    refine ⟨light_reverse p _ (fun j => hp j) hm,hz,Y,hY,hmin,?_,?_⟩
    · intro z hpos
      obtain ⟨_,_,hopt,hu⟩ := hf z hpos
      rw [he]
      exact hu.trans (div_le_div_of_nonneg_right (hopt Y hY) (by positivity))
    · simpa only [he,Fintype.card_fin] using hr

end BoundaryDomains.Compiler
