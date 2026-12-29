import Theoretical.Foundations.BusyScales.ScaleOrders
import Theoretical.Foundations.Busy.ShiftProgram

/-! # Embedding all short specializations at one graph size -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {F : Samples} {e c n : ℕ}

theorem room_for_index (hn : paddingScale (F.overhead c) 0 ≤ n)
    (he : length e ≤ inverseScale (F.overhead c) n) :
    length (Nat.pair c e) ≤ n ∧ F.N (Nat.pair c e) ≤ n := by
  have h := inverse_upper hn (k:=inverseScale (F.overhead c) n) le_rfl
  exact max_le_iff.mp ((padding_bounds (u:=F.overhead c) he).trans h)

theorem short_invocation (he : length e ≤ n) :
    length (Nat.pair c e) ≤ paddingScale (searchLength c) n := by
  exact padding_bounds (u:=searchLength c) he

end BoundaryDomains.Effective
