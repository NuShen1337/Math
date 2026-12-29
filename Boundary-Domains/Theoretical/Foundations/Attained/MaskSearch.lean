import Theoretical.Foundations.Attained.MaskExist
import Theoretical.Foundations.EffectiveGraphs.GraphRun

/-! # A uniform procedure constructing a bounded bit matrix -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem produce_mask {m n : A → ℕ} {r : A → ℕ → ℕ → Prop}
    (hm : Run Zero m) (hn : Run Zero n)
    (hr : Computes Zero (fun p : A × ℕ × ℕ => r p.1 p.2.1 p.2.2)) :
    ∃ b : A → ℕ, Run Zero b ∧ ∀ a, Mask (m a) (n a) (r a) (b a) := by
  have ha : Run Zero (fun c : ((A × ℕ) × ℕ) × ℕ => c.1.1.1) := Run.fst.left.left
  have hb : Run Zero (fun c : ((A × ℕ) × ℕ) × ℕ => c.1.1.2) := Run.fst.left.right
  have hi : Run Zero (fun c : ((A × ℕ) × ℕ) × ℕ => c.1.2) := Run.fst.right
  have hj : Run Zero (fun c : ((A × ℕ) × ℕ) × ℕ => c.2) := Run.snd
  have hr' := hr.comp (ha.pair (hi.pair hj))
  have he := (((hb.bit (hi.npair hj)).iff hr').all_lt
    (hn.comp Run.fst.left)).all_lt (hm.comp Run.fst)
  exact he.select (fun a => mask_exists (m a) (n a) (r a))

end BoundaryDomains.Attained
