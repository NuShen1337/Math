import Theoretical.Foundations.RealInput.RationalDigits

/-! # Reading reduced coefficients even for noncanonical input codes -/

noncomputable section
namespace BoundaryDomains.RealInput

open EtrInput Effective FiniteTest
open scoped Classical

variable {A : Type} [Primcodable A]

theorem rational_digits : Primrec (fun n : ℕ => ratCode (read n)) := by
  have ha : Primrec (fun n : ℕ => n.unpair.1) := at_left .id
  have hb := at_left (at_right (A := ℕ) .id)
  have hd := at_right (at_right (A := ℕ) .id)
  have hi := Primrec.nat_sub.comp ha hb
  have hj := Primrec.nat_sub.comp hb ha
  have hg := gcd_succ.comp hi hd
  have hh := gcd_succ.comp hj hd
  have hx := binary_number.comp (Primrec.nat_div.comp hi hg)
  have hy := binary_number.comp (Primrec.nat_div.comp hj hh)
  have hu := binary_number.comp (Primrec.nat_div.comp (Primrec.succ.comp hd) hg)
  have hv := binary_number.comp (Primrec.nat_div.comp (Primrec.succ.comp hd) hh)
  refine (Primrec.ite (Primrec.nat_le.comp hb ha)
    (append_word (append_word hx (.const (binary 0))) hu)
    (append_word (append_const (binary 0) hy) hv)).of_eq ?_
  intro n
  exact (fraction_digits n.unpair.1 n.unpair.2.unpair.1 n.unpair.2.unpair.2).symm

end BoundaryDomains.RealInput
