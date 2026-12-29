import Theoretical.Foundations.Attained.PairLabels

/-! # Complement edges can meet only valid labels -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {a : Board} {i j : Fin (bound a.1)}

theorem support (h : (allPairs a).Gᶜ.Adj i j) : valid a i ∧ valid a j := by
  obtain ⟨hne,hn⟩ := ((allPairs a).G.compl_adj i j).mp h
  by_contra bad
  exact hn ⟨hne,fun he => bad ⟨he.1,he.2.1⟩,fun he => bad ⟨he.2.1,he.1⟩⟩

theorem pair_equivalence (hi : valid a i) (hj : valid a j) :
    (allPairs a).Gᶜ.Adj i j ↔
      (conflict (signed a) (response a))ᶜ.Adj ⟨records a.1 i,hi⟩ ⟨records a.1 j,hj⟩ := by
  have hn : (⟨records a.1 i,hi⟩ : Flip (signed a) (response a)) ≠ ⟨records a.1 j,hj⟩ ↔
      i ≠ j := by
    apply not_congr
    exact ⟨fun he => (records_bijective a.1).1 (congrArg Subtype.val he),
      fun he => Subtype.ext (congrArg (fun l => records a.1 l.val) he)⟩
  refine ((allPairs a).G.compl_adj i j).trans (Iff.trans ?_
    ((conflict (signed a) (response a)).compl_adj _ _).symm)
  change i ≠ j ∧ ¬(i ≠ j ∧ ¬allows a i j ∧ ¬allows a j i) ↔
    (⟨records a.1 i,hi⟩ : Flip (signed a) (response a)) ≠ ⟨records a.1 j,hj⟩ ∧
      ¬((⟨records a.1 i,hi⟩ : Flip (signed a) (response a)) ≠ ⟨records a.1 j,hj⟩ ∧
        ¬Before (R := signed a) (g := response a) ⟨records a.1 i,hi⟩ ⟨records a.1 j,hj⟩ ∧
        ¬Before (R := signed a) (g := response a) ⟨records a.1 j,hj⟩ ⟨records a.1 i,hi⟩)
  rw [hn,before_iff hi hj,before_iff hj hi]
  simp only [allows,hi,hj,true_and]

end BoundaryDomains.Attained
