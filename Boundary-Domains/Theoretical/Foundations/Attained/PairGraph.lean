import Theoretical.Foundations.Attained.PairBefore

/-! # Effective construction of the padded conflict graph -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem pairs_edge (a : Board) (i j : ℕ) :
    (allPairs a).edge i j ↔ i < bound a.1 ∧ j < bound a.1 ∧
      i ≠ j ∧ ¬allows a i j ∧ ¬allows a j i := by
  constructor
  · rintro ⟨hi,hj,hne,h,h'⟩
    exact ⟨hi,hj,fun he => hne (Fin.ext he),h,h'⟩
  · rintro ⟨hi,hj,hne,h,h'⟩
    exact ⟨hi,hj,fun he => hne (congrArg Fin.val he),h,h'⟩

theorem all_pairs_run : Run Zero allPairs := by
  have ha : Run Zero (@Prod.fst Board (ℕ × ℕ)) := Run.fst
  have hi : Run Zero (fun p : Board × ℕ × ℕ => p.2.1) := Run.snd.left
  have hj : Run Zero (fun p : Board × ℕ × ℕ => p.2.2) := Run.snd.right
  have hn := pair_bound ha.left
  exact Run.graph (pair_bound Run.id.left)
    (((hi.nlt hn).and ((hj.nlt hn).and ((hi.neqNat hj).not.and
      ((check_allows ha hi hj).not.and (check_allows ha hj hi).not)))).ext
        fun _ => (pairs_edge _ _ _).symm)

end BoundaryDomains.Attained
