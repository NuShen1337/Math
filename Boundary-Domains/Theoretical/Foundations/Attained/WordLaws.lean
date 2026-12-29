import Statement.Foundations.Attained.PaddedPairs
import Theoretical.Foundations.Attained.CircuitEval

/-! # Legality and the strict comparison on pair labels -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem head_lt (q i : ℕ) : headNum q i < 2^q :=
  Nat.mod_lt _ (by positivity)

theorem tail_lt (q i : ℕ) : tailNum q i < 2^q :=
  Nat.mod_lt _ (by positivity)

theorem passed (a : Board) (x y : ℕ) :
    Compatible (signed a) (digits a.1 x) (digits a.1 y) ↔ passes a x y := by
  simp only [Compatible,History,Fin.forall_iff,digits,signed,Bool.le_iff_imp,passes,preserves]

theorem legal_iff (a : Board) (i : ℕ) :
    valid a i ↔ headNum a.1 i < tailNum a.1 i ∧
      passes a (headNum a.1 i) (tailNum a.1 i) ∧
      ¬(accepts a.1 a.2.2.1 (headNum a.1 i) ↔ accepts a.1 a.2.2.1 0) ∧
      (accepts a.1 a.2.2.1 (tailNum a.1 i) ↔ accepts a.1 a.2.2.1 0) := by
  have hz : 0 < 2^a.1 := by positivity
  simp only [valid,Legal,records,digits_lt (head_lt _ _) (tail_lt _ _),passed,Ne,
    Bool.eq_iff_iff,← digits_zero a.1,response_digits _ hz,
    response_digits _ (head_lt _ _),response_digits _ (tail_lt _ _)]

theorem before_iff {a : Board} {i j : ℕ} (hi : valid a i) (hj : valid a j) :
    Before (R := signed a) (g := response a) ⟨records a.1 i,hi⟩ ⟨records a.1 j,hj⟩ ↔
      ordered a i j := by
  simp only [Before,records,digits_lt (tail_lt _ _) (head_lt _ _),ordered,passed]

end BoundaryDomains.Attained
