import Theoretical.Inverse.DiagramInput.PrintedBound

/-! # All residuals in the graph payment occur on the tape -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R] [Algebra ℂ R]
  {D : Scale R} {A B X Y Z : R}
  {a b c s x y z r : ℝ} {t n k : ℕ}

open Payment
variable {f : ℕ → Mark} {T : ℕ → ℕ} {l m j i : ℕ} {g : Core → R}
  {e : Finset (Fin n × Fin n)} {G : SimpleGraph (Fin n)}

theorem graph_account (hy : 0 ≤ y)
    (h : ∀ a, graphRows e a → D.rk (inspect g a) ≤ y) :
    account D e (g keyP) (g keyZ) (lens (g keyV)) ≤
      (n:ℝ)*y+n*y+(n*n:ℕ)*y := by
  let a (i : Fin n) := look g i.val
  have hs : shifts D (g keyP) (g keyZ) n ≤ n*y := by
    exact count_tests _ (fun j hj => h (.shift j) hj) hy (shift_card n)
  have hd : defects D a ≤ n*y := by
    exact count_tests _ (fun i _ => h (.square i.val) i.isLt) hy (by simp)
  have he : clashes D a e ≤ (n*n:ℕ)*y :=
    count_tests e (fun b hb => h (.edge b.1.val b.2.val) ⟨b,hb,rfl,rfl⟩) hy (arc_card _)
  exact add_le_add (add_le_add hs hd) he

theorem pool_paid (g : Core → R) (n : ℕ) :
    pool g n=paid n (g keyP) (g keyZ) (lens (g keyV)) := by
  rw [pool,← Fin.sum_univ_eq_sum_range]
  rfl

theorem graph_reader (h : Spelling f m l n (graphRows e)) (hn : n ≤ t+1)
    (hy : 0 ≤ y)
    (hs : ∀ j ≤ l, D.rk (computed (convert true f) m g j) ≤ y)
    (hv : D.rk (paid n (g keyP) (g keyZ) (lens (g keyV))) ≤ x+
      ((n:ℝ)+1)*account D e (g keyP) (g keyZ) (lens (g keyV))) :
    D.rk (earned (convert true f) m g l) ≤ x+64^(t+1)*y := by
  rw [h.graph_output,pool_paid]
  apply le_trans hv
  have he := graph_account hy (h.testing hs)
  exact add_le_add_right ((mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ (n:ℝ)+1)).trans (graph_charge hn hy)) _

end BoundaryDomains.Controller
