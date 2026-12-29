import Theoretical.Foundations.Attained.SignRun
import Theoretical.Foundations.Attained.WordLaws

/-! # Effective enumeration of the valid pairs -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {q x : A → ℕ} {a : A → Board}

theorem word_bound (hq : Run Zero q) : Run Zero (fun u => 2^q u) :=
  (Run.const 2).npow hq

theorem pair_bound (hq : Run Zero q) : Run Zero (fun u => bound (q u)) :=
  (word_bound hq).nmul (word_bound hq)

theorem head_run (hq : Run Zero q) (hx : Run Zero x) : Run Zero (fun u => headNum (q u) (x u)) :=
  (hx.ndiv (word_bound hq)).nmod (word_bound hq)

theorem tail_run (hq : Run Zero q) (hx : Run Zero x) : Run Zero (fun u => tailNum (q u) (x u)) :=
  hx.nmod (word_bound hq)

theorem check_valid (ha : Run Zero a) (hx : Run Zero x) :
    Computes Zero (fun u => valid (a u) (x u)) := by
  have hr := head_run ha.left hx
  have hs := tail_run ha.left hx
  have hz := observe ha (Run.const 0)
  exact ((hr.nlt hs).and ((check_passes ha hr hs).and
    (((observe ha hr).iff hz).not.and ((observe ha hs).iff hz)))).ext fun _ =>
      (legal_iff _ _).symm

theorem check_inhabited : Computes Zero inhabitedPairs :=
  (check_valid Run.fst Run.snd).ex_lt (pair_bound Run.id.left)

end BoundaryDomains.Attained
