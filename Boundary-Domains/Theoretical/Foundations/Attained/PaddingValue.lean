import Theoretical.Foundations.Attained.LabelFold
import Theoretical.Foundations.Attained.PairAccess

/-! # The empty set of legal pairs and the affine threshold comparison -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem no_pair_value {a : Board} (h : ¬inhabitedPairs a) (d : ℕ) :
    optimum .complex (conflict (signed a) (response a)).Adj d 0 = 0 := by
  have : IsEmpty (Flip (signed a) (response a)) :=
    ⟨fun b => h ((legal_exists a).mpr ⟨b⟩)⟩
  obtain ⟨P,_,hp⟩ := optimum_attained .complex (conflict (signed a) (response a)).Adj d le_rfl
  rw [← hp]
  simp [score,totalRank]

theorem reaches_cut (a : Board) (d : ℕ) :
    reaches a d ↔ 0 < d ∧
      (cut a : ℝ) ≤ optimum .complex (conflict (signed a) (response a)).Adj d 0 := by
  have hb : (bias a : ℝ) =
      if response a (fun _ => false) = response a (fun _ => true) then 0 else 1 := by
    simp [bias]
  rw [reaches,projective,← hb,cut]
  push_cast
  exact and_congr_right fun _ => by constructor <;> intro h <;> linarith

end BoundaryDomains.Attained
