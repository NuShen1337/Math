import Statement.Foundations.RealInput.ElementaryParts
import Theoretical.Foundations.EtrInput.AssignmentExtension
import Theoretical.Foundations.EtrInput.SyntaxEquations

/-! # Eliminating rational constants and subtraction by a positive denominator -/

noncomputable section
namespace BoundaryDomains.RealInput

open EtrInput Effective FiniteTest
open scoped Classical

theorem ones_elementary (n : ℕ) : elementary (ones n) := by
  induction n with
  | zero => exact .literal (.inl rfl)
  | succ n h => exact .add h (.literal (.inr rfl))

theorem ones_eval (n : ℕ) (v : Bits → ℝ) : (ones n).eval v = n := by
  induction n <;> simp_all [ones,Arithmetic.eval]

theorem represents.add {p q : Arithmetic} {u w : RatioParts Arithmetic}
    (hp : represents p u) (hq : represents q w) :
    represents (.addition p q) (plusParts Arithmetic.addition Arithmetic.product u w) := by
  obtain ⟨a,b,c,he⟩ := hp
  obtain ⟨i,j,k,hf⟩ := hq
  refine ⟨.add (.mul a k) (.mul i c),.add (.mul b k) (.mul j c),.mul c k,fun v =>
    ⟨mul_pos (he v).1 (hf v).1,?_⟩⟩
  simp only [plusParts,Arithmetic.eval]
  linear_combination (w.2.2.eval v) * (he v).2 + (u.2.2.eval v) * (hf v).2

theorem represents.mul {p q : Arithmetic} {u w : RatioParts Arithmetic}
    (hp : represents p u) (hq : represents q w) :
    represents (.product p q) (timesParts Arithmetic.addition Arithmetic.product u w) := by
  obtain ⟨a,b,c,he⟩ := hp
  obtain ⟨i,j,k,hf⟩ := hq
  refine ⟨.add (.mul a i) (.mul b j),.add (.mul a j) (.mul b i),.mul c k,fun v =>
    ⟨mul_pos (he v).1 (hf v).1,?_⟩⟩
  simp only [timesParts,Arithmetic.eval]
  linear_combination (q.eval v * w.2.2.eval v) * (he v).2 +
    (u.1.eval v - u.2.1.eval v) * (hf v).2

theorem represents_constant (u : ℕ) :
    represents (.rational (read u))
      (ones u.unpair.1,ones u.unpair.2.unpair.1,ones (u.unpair.2.unpair.2+1)) := by
  refine ⟨ones_elementary _,ones_elementary _,ones_elementary _,fun v => ?_⟩
  have h : (read u : ℚ) = ((u.unpair.1:ℚ) - u.unpair.2.unpair.1) /
      (u.unpair.2.unpair.2 + 1) := rfl
  simp only [ones_eval,Arithmetic.eval,h,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,
    Rat.cast_add,Rat.cast_one,Nat.cast_add,Nat.cast_one]
  exact ⟨by positivity,div_mul_cancel₀ _ (by positivity)⟩

theorem parts_correct (n : ℕ) : represents (rewrite (parse n)) (parts n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [parts,parse]
      exact ⟨.literal (.inl rfl),.literal (.inl rfl),.literal (.inr rfl),fun v => by simp [Arithmetic.eval,rewrite]⟩
    | succ n =>
      have h₁ := ih n.unpair.2.unpair.1
        (Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _)))
      have h₂ := ih n.unpair.2.unpair.2
        (Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _)))
      rw [parts,parse]
      split
      · exact ⟨.name _,.literal (.inl rfl),.literal (.inr rfl),fun v => by simp [Arithmetic.eval,rewrite]⟩
      split
      · exact represents_constant _
      split
      · exact h₁.add h₂
      · exact h₁.mul h₂

end BoundaryDomains.RealInput
