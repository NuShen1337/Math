import Statement.Foundations.Alternation.Formula
import Theoretical.Foundations.Alternation.ClockOrder

/-! # The designated openings are recognized by a quadratic-size formula -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

variable {ι : Type*}

theorem literal_correct (x y : Word ι) (i : ι) :
    (literal y i).eval x = true ↔ x i = y i := by
  unfold literal
  cases h : y i <;> simp [Circuit.eval]

theorem match_correct (x y : Word ι) (l : List ι) :
    (equalTo y l).eval x = true ↔ ∀ i ∈ l, x i = y i := by
  induction l with
  | nil => simp [equalTo,Circuit.eval]
  | cons i l ih =>
    change (Circuit.both (literal y i) (equalTo y l)).eval x = true ↔ _
    simp [Circuit.eval,literal_correct,ih]

theorem matches_correct (X : SimpleGraph (Fin n)) (x : Word (Slot n)) (l : List (Fin n)) :
    (matchesAny X l).eval x = true ↔ ∃ i ∈ l, x = start X i := by
  induction l with
  | nil => simp [matchesAny,Circuit.eval]
  | cons i l ih =>
    change (Circuit.either (equalTo (start X i) univ.toList) (matchesAny X l)).eval x = true ↔ _
    simp [Circuit.eval,match_correct,ih,funext_iff]

theorem circuit_correct (X : SimpleGraph (Fin n)) (x : Word (Slot n)) :
    (recognizer X).eval x = output X x := by
  apply Bool.eq_iff_iff.mpr
  simp [recognizer,matches_correct,output]

theorem match_size (y : Word ι) (l : List ι) :
    (equalTo y l).size ≤ 3*l.length + 1 := by
  induction l with
  | nil => simp [equalTo,Circuit.size]
  | cons i l ih =>
    change (Circuit.both (literal y i) (equalTo y l)).size ≤ _
    have hh : (literal y i).size ≤ 2 := by unfold literal; split <;> simp [Circuit.size]
    rw [Circuit.size,List.length_cons]
    omega

theorem matches_size (X : SimpleGraph (Fin n)) (l : List (Fin n)) :
    (matchesAny X l).size ≤ l.length * (3*Fintype.card (Slot n) + 2) + 1 := by
  induction l with
  | nil => simp [matchesAny,Circuit.size]
  | cons i l ih =>
    change (Circuit.either (equalTo (start X i) univ.toList) (matchesAny X l)).size ≤ _
    have hh := match_size (start X i) univ.toList
    rw [length_toList,card_univ] at hh
    rw [Circuit.size,List.length_cons,add_mul,one_mul]
    omega

theorem circuit_size (X : SimpleGraph (Fin n)) :
    (recognizer X).size ≤ n*(9*n+8)+1 := by
  have hc : Nat.clog 2 n ≤ n :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_two_pow_self).le
  unfold recognizer
  refine (matches_size X univ.toList).trans ?_
  rw [length_toList,card_univ,Fintype.card_fin,slot_count]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

end BoundaryDomains.Flips
