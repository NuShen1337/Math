import Theoretical.Foundations.Attained.ReadWord

/-! # Decoding every finite Boolean transcript and its two endpoints -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem numbered (q : ℕ) (a : Fin (2^q)) :
    indexWords q a = toLex (digits q a.val) := by
  let e : Fin (2^q) → Lex (Word (Fin q)) := fun i => toLex (digits q i.val)
  have he : Function.Bijective e := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => ?_,by simp [Word]⟩
    exact Fin.ext (digits_unique i.isLt j.isLt (congrArg ofLex h))
  let g : Fin (2^q) ≃o Lex (Word (Fin q)) :=
    { Equiv.ofBijective e he with
      map_rel_iff' := by
        intro i j
        change toLex (digits q i.val) ≤ toLex (digits q j.val) ↔ i ≤ j
        rw [← not_lt,← not_lt]
        exact not_congr (digits_lt j.isLt i.isLt) }
  exact congrArg (fun f : Fin (2^q) ≃o Lex (Word (Fin q)) => f a) (Subsingleton.elim _ g)

theorem read_index (x : Word (Fin n)) : digits n (indexOf x) = x := by
  exact congrArg ofLex ((numbered n _).symm.trans ((indexWords n).apply_symm_apply (toLex x)))

theorem index_lt (x : Word (Fin n)) : indexOf x < 2^n :=
  ((indexWords n).symm (toLex x)).isLt

theorem index_digits {x : ℕ} (h : x < 2^n) : indexOf (digits n x) = x :=
  digits_unique (index_lt _) h (read_index _)

theorem digits_zero (q : ℕ) : digits q 0 = fun _ => false := by
  ext i
  simp [digits]

theorem digits_max (q : ℕ) : digits q (2^q-1) = fun _ => true := by
  ext i
  simp [digits,Nat.testBit_two_pow_sub_one,show q-1-i.val < q by omega]

end BoundaryDomains.Attained
