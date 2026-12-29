import Statement.Inverse.DiagramInput.GraphJob
import Theoretical.Inverse.Printer.PrintRange

/-! # Counting the tested shifts, vertices and arcs -/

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

theorem arcs_cover (G : SimpleGraph (Fin n)) : Covers G (arcs G) := by
  intro i j hij
  exact Or.inl (mem_filter.mpr ⟨mem_univ _,hij⟩)

theorem observed_le (f : ℕ → Mark) (m j : ℕ) : (observe f m j).count ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [observe]
    cases (f (m+j)).act <;> simp only [advance] <;> omega

theorem printed_size {L : ℕ → Effective.Graph} (h : GraphPrint f T L) (i : ℕ) :
    (L i).n ≤ T i+1 := by
  rw [← (h.words i).posted]
  exact (observed_le _ _ _).trans ((Nat.sub_le _ _).trans (Nat.le_succ _))

omit [Algebra ℂ R] in
theorem count_tests {F : I → R} (s : Finset I) (h : ∀ i ∈ s, D.rk (F i) ≤ y)
    (hy : 0 ≤ y) (hc : s.card ≤ k) :
    ∑ i ∈ s, D.rk (F i) ≤ (k:ℝ)*y := by
  apply le_trans (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hy

theorem arc_card (e : Finset (Fin n × Fin n)) : e.card ≤ n*n := by
  simpa using card_le_univ e

theorem shift_card (n : ℕ) : ((range n).erase 0).card ≤ n :=
  (card_le_card (erase_subset _ _)).trans_eq (card_range _)

end BoundaryDomains.Controller
