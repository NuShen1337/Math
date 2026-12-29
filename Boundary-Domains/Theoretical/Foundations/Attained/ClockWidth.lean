import Theoretical.Foundations.Attained.MaskSearch

/-! # Effective computation of the binary clock width -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem width_eq (n i : ℕ) :
    Nat.clog 2 n = i ↔ n ≤ 2^i ∧ ∀ j < i, ¬n ≤ 2^j := by
  have h (j : ℕ) := Nat.clog_le_iff_le_pow (x := n) (y := j) (by decide : 1 < 2)
  constructor
  · rintro rfl
    exact ⟨(h _).mp le_rfl,fun j hj e => hj.not_ge ((h j).mpr e)⟩
  · rintro ⟨hi,hj⟩
    exact Nat.le_antisymm ((h i).mpr hi)
      (le_of_not_gt fun hu => hj _ hu ((h _).mp le_rfl))

theorem width_run : Run Zero width := by
  have ha : Run Zero (@Prod.fst ℕ ℕ) := Run.fst
  have hi : Run Zero (@Prod.snd ℕ ℕ) := Run.snd
  have hj : Run Zero (@Prod.snd (ℕ × ℕ) ℕ) := Run.snd
  have he := (ha.nle ((Run.const 2).npow hi)).and
    (((ha.comp Run.fst).nle ((Run.const 2).npow hj)).not.all_lt hi)
  exact (Run.of_graph (f := Nat.clog 2) he fun n i => (width_eq n i).symm).nadd (Run.const 2)

theorem length_run : Run Zero length :=
  width_run.nadd (Run.id.nadd Run.id)

end BoundaryDomains.Attained
