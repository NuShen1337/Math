import Paper.Inverse.Shortening.ShortModels
import Paper.Inverse.Shortening.GateLength

/-! # Theorem 14.2. Shortening a finite rational program -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

variable [Fintype J] (L : J → Expr V)

theorem short_size :
    (rows L).length ≤ 1 + ∑ j, (1 + depth (multiplicity (terms (L j))) * (expand (L j)).length
      + ∑ i, (terms (L j) i).2.length) := by
  rw [rows]
  split
  · exact Nat.le_add_right 1 _
  · rw [bundle_length]
    refine le_trans (Finset.sum_le_sum fun j _ => (equation_size (terms (L j))).1) ?_
    simp only [Fintype.card_fin]
    exact Nat.le_add_left _ _

theorem shortening :
    1 ≤ factor L ∧ 0 < (rows L).length ∧
    (∀ i : Fin (rows L).length, charged (rows L)[i].letters ≤ 8) ∧
    (∀ (F : Coeff) (d : ℕ) (t : ℝ), 0 ≤ t →
      price F L d (factor L*t) ≤ price F (shorten L) d t) ∧
    (∀ (d : ℕ) (t : ℝ), 0 ≤ t →
      price .complex (shorten L) d (factor L*t) ≤ price .complex L d t) ∧
    (∀ d, price .complex (shorten L) d 0 = price .complex L d 0) ∧
    limiting .complex (shorten L) = limiting .complex L ∧
    (Nonempty (HSModel .complex (shorten L)) ↔ Nonempty (HSModel .complex L)) ∧
    (Nonempty (RankModel .complex (shorten L)) ↔ Nonempty (RankModel .complex L)) := by
  exact ⟨factor_one L,rows_nonempty L,fun _ => length_bound _,read_price L,build_price L,
    strict_price L,same_limit L,same_hs L,same_rank L⟩

end BoundaryDomains.Short
