import Statement.Foundations.FiniteTestFormula.NumberReader
import Theoretical.Foundations.FiniteTestLoops.WordTable
import Mathlib.Data.Rat.Lemmas

/-! # Computing the reduced fraction at the degree threshold -/

noncomputable section
namespace BoundaryDomains.Bounded

open Effective
open FiniteTest hiding Test
open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem gcd_eleven (hn : Quick S n) : Quick S (fun a => Nat.gcd 11 (n a)) := by
  have hi := hn.remainder (k := 11) (by decide)
  apply (hi.lookup (u := fun i _ => i.val.gcd 11) (fun _ => Quick.const _)).ext
  intro a
  exact (Nat.gcd_rec _ _).symm

theorem numerator_eleven (n : ℕ) :
    ((n:ℚ)/11).num = ((n/(Nat.gcd 11 n):ℕ):ℤ) := by
  change ((n:ℚ)/(11:ℕ)).num = _
  rw [Rat.natCast_div_eq_divInt,Rat.num_divInt,Int.gcd_natCast_natCast,
    show (↑(11:ℕ):ℤ).sign = 1 by decide,one_mul,Int.natCast_ediv]

theorem denominator_eleven (n : ℕ) :
    ((n:ℚ)/11).den = 11 / Nat.gcd 11 n := by
  change ((n:ℚ)/(11:ℕ)).den = _
  rw [Rat.natCast_div_eq_divInt,Rat.den_divInt,Int.gcd_natCast_natCast,
    ite_eq_right (by decide : (↑(11:ℕ):ℤ) ≠ 0)]
  rfl

end BoundaryDomains.Bounded
