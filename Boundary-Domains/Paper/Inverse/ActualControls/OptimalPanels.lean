import Paper.Inverse.ActualControls.ChargedPanels
import Paper.Inverse.GraphScore.SharpPrice

/-! # All strict optimizers saturate their control cliques below as well as at the cap -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader Program Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m : ℕ} {V W J : Type} {F : Coeff} {z : ℝ}
variable [Fintype J] {L : J → Row V}

theorem optimal_panels {T : Table (Sharp L (2^240)) (11*m)} (hm : 0 < m)
    (h : Fits .complex (sharpGraph L (2^240)) 0 T)
    (hi : score T = optimum .complex (sharpGraph L (2^240)) (11*m) 0) :
    ∃ (P : Table (Node L) (11*m)) (X : Table J (11*m)),
      Fits .complex (sharpEdge L) 0 (Sum.elim P X) ∧
      (∀ w, ∃ i, sharpName L (2^240) i = sharpName L (2^240) w ∧
        T i = Sum.elim P X (sharpName L (2^240) w) ∧ (T w).rank ≤ (T i).rank) ∧
      score T = score (Sum.elim P X ∘ sharpName L (2^240)) ∧
      ∀ j b, totalRank (P ∘ (setup L).layout.label (markAt L j b)) = 11*m := by
  obtain ⟨P,X,hp,hw,hs⟩ := select_sharp h le_rfl
  have ht : (0:ℝ) ≤ 1/2^102 := by positivity
  have he := (copy_fits hp (sharpName L (2^240))).le_optimum
  obtain ⟨U,hu⟩ := sharp_remainder hp le_rfl ht (B:=2^240) (by decide)
  rw [mul_zero] at hu
  obtain ⟨Y,hy,hr⟩ := sharp_realize L (2^240) (tuple_feasible U) (le_refl (0:ℝ))
  have hb : score Y ≤ score (Sum.elim P X ∘ sharpName L (2^240)) :=
    hy.le_optimum.trans (hi.symm.le.trans hs)
  rw [score,score,div_le_div_iff_of_pos_right (by positivity)] at hb
  have hk : totalRank Y ≤ totalRank (Sum.elim P X ∘ sharpName L (2^240)) :=
    by exact_mod_cast hb
  refine ⟨P,X,hp,hw,le_antisymm hs (he.trans hi.symm.le),saturated_marks hp ht ?_⟩
  by_contra hn
  have hg := Nat.mul_pos (show 0 < 2^240-11*2^53 by decide) (Nat.pos_of_ne_zero hn)
  omega

end BoundaryDomains.Compiler
