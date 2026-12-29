import Paper.Foundations.Costs.FieldRepair
import Theoretical.Foundations.RankObstruction.Integral

/-! # A denominator per vertex charges one trace for each tested product -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Classical

variable {V : Type*} [Fintype V] {d : ℕ} {F : Coeff}

theorem denominator_cost (E : V → V → Prop) (P : Table V d)
    (hp : ∀ v, IsProjection (P v)) (hc : ∀ v i j, F.admits (P v i j))
    (b : V → ℕ) (hb : ∀ v, 0 < b v)
    (clear : ∀ v, ∃ U : Block GaussianInt d d,
      U.map GaussianInt.toComplex = (b v:ℂ) • P v) :
    score P - optimum F E d 0 ≤ (violations E P 0:ℝ)/d ∧
    (violations E P 0:ℝ)/d ≤
      (∑ v, ∑ u, if E u v then (b u:ℝ)*b v*(P u * P v).trace.re else 0)/d := by
  constructor
  · have h := (strict_rank_penalty F E d).2 (show
        score P - (violations E P 0:ℝ)/d ∈ {s : ℝ | ∃ P : Table V d,
          (∀ v, IsProjection (P v)) ∧ (∀ v i j, F.admits (P v i j)) ∧
          score P - (violations E P 0:ℝ)/d = s} from ⟨P,hp,hc,rfl⟩)
    linarith
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simp only [violations,Nat.cast_sum]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
    by_cases he : E u v
    · simp only [he,↓reduceIte,badCount_at_zero]
      obtain ⟨U,hU⟩ := clear u
      obtain ⟨W,hW⟩ := clear v
      exact (cleared_edge (hp u) (hp v) (hb u) (hb v) U W hU hW).1
    · simp [he]

end BoundaryDomains
