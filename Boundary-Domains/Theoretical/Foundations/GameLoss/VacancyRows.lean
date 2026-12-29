import Theoretical.Foundations.GameLoss.RowEnergy

/-! # Vacancies account for the entire deficit, including the extra question -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

open Bounds

variable {N K : Strategy m n d}

theorem residual_projection {U : Table (Fin n) d} (hu : Clique U) :
    IsProjection (residual U) := by
  exact complement hu.projection

theorem vacancy_nonneg (U : Table (Fin n) d) : 0 ≤ vacancy U := by
  exact Nat.cast_nonneg _

theorem vacancy_of_clique {U : Table (Fin n) d} (hu : Clique U) :
    vacancy U = (d:ℝ) - totalRank U := by
  rw [eq_sub_iff_add_eq,add_comm,vacancy,residual,← hu.rank_total]
  exact_mod_cast Residual.complement_rank hu.projection

theorem Patched.missing_eq (hr : Patched L N z) (hp : IsProjection (L none)) :
    missing L = ((1-L none).rank:ℝ) + ∑ x, vacancy (N x) := by
  have hh : ((L none).rank:ℝ) + (1-L none).rank = d := by
    exact_mod_cast Residual.complement_rank hp
  simp only [missing,table_count,Nat.cast_add,Nat.cast_one,Nat.cast_sum,
    vacancy_of_clique (hr.row _),hr.sum_ranks,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  linarith

theorem unassigned_rank {U : Table (Fin n) d} (hu : Clique U) :
    (residual U).rank + totalRank U = d := by
  rw [add_comm,← hu.rank_total]
  exact Residual.complement_rank hu.projection

end BoundaryDomains.Saturation
