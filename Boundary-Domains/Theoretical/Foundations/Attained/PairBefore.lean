import Theoretical.Foundations.Attained.PairRun

/-! # Effective comparison of two blocks in both directions -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {x y : A → ℕ} {a : A → Board}

theorem check_ordered (ha : Run Zero a) (hx : Run Zero x) (hy : Run Zero y) :
    Computes Zero (fun u => ordered (a u) (x u) (y u)) := by
  have hx₁ := head_run ha.left hx
  have hx₂ := tail_run ha.left hx
  have hy₁ := head_run ha.left hy
  have hy₂ := tail_run ha.left hy
  exact (hx₂.nlt hy₁).and ((check_passes ha hx₁ hy₁).and ((check_passes ha hx₁ hy₂).and
    ((check_passes ha hx₂ hy₁).and (check_passes ha hx₂ hy₂))))

theorem check_allows (ha : Run Zero a) (hx : Run Zero x) (hy : Run Zero y) :
    Computes Zero (fun u => allows (a u) (x u) (y u)) :=
  (check_valid ha hx).and ((check_valid ha hy).and (check_ordered ha hx hy))

end BoundaryDomains.Attained
