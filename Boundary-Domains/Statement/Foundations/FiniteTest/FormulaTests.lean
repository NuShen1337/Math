import Statement.Foundations.FiniteTest.RealSyntax

/-! # A natural numbering for real feasibility -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def parse : ℕ → Term
  | 0 => .const 0
  | n+1 =>
    if n.unpair.1 = 0 then .coord (read n.unpair.2)
    else if n.unpair.1 = 1 then .const (read n.unpair.2)
    else if n.unpair.1 = 2 then .plus (parse n.unpair.2.unpair.1) (parse n.unpair.2.unpair.2)
    else .times (parse n.unpair.2.unpair.1) (parse n.unpair.2.unpair.2)
termination_by n => n
decreasing_by
  all_goals first
    | exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
    | exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))

instance : Alphabet Term where
  read := parse
  onto := by
    intro f
    induction f with
    | coord i =>
      obtain ⟨k,hk⟩ := Alphabet.onto i
      exact ⟨Nat.pair 0 k + 1,by rw [parse,Nat.unpair_pair];simp [hk]⟩
    | const q =>
      obtain ⟨k,hk⟩ := Alphabet.onto q
      exact ⟨Nat.pair 1 k + 1,by rw [parse,Nat.unpair_pair];simp [hk]⟩
    | plus _ _ ha hb =>
      obtain ⟨i,rfl⟩ := ha
      obtain ⟨j,rfl⟩ := hb
      exact ⟨Nat.pair 2 (Nat.pair i j) + 1,by rw [parse,Nat.unpair_pair];simp⟩
    | times _ _ ha hb =>
      obtain ⟨i,rfl⟩ := ha
      obtain ⟨j,rfl⟩ := hb
      exact ⟨Nat.pair 3 (Nat.pair i j) + 1,by rw [parse,Nat.unpair_pair];simp⟩

/-- The real closed field decision input is a single, arbitrary
integer-indexed arithmetic expression with rational constants. -/
def RealDecision : Prop := Computes Zero ZeroExists

end BoundaryDomains.FiniteTest
