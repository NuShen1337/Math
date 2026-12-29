import Theoretical.Inverse.CoupledSquares.LinksAsEdges
import Theoretical.Foundations.Reader.SignRules

/-! # Reading multiplication and commutation at the canonical occurrences -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Forms Reader Pauli
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}
variable {F : Coeff} {i j : Fin r} {q q' : Context r} {c e : Cell} {v : Label r}

variable {T : Family r d}

theorem read_sign (h : ∀ q, Resolution 1 (T q)) (v : Label r) :
    Symmetry 1 (read T v) :=
  sign_of_square ((h _).sign_star _) ((h _).sign_square _)

theorem read_mul (h : ∀ q, Resolution 1 (T q)) (hs : Consistent T δ) (q : Context r) :
    ‖read T (left q)*read T (right q) - sign (T q) .pair‖ ≤ 2*δ := by
  have hl := sign_of_square ((h q).sign_star .fst) ((h q).sign_square .fst)
  rw [← (h q).pair_sign]
  refine (mul_control (sign_norm (read_sign h _)) (sign_norm hl)).trans ?_
  linarith [hs _ _ _ (occurs_left q),hs _ _ _ (occurs_right q)]

theorem read_commute (h : ∀ q, Resolution 1 (T q)) (hs : Consistent T δ) (q : Context r) :
    ‖read T (left q)*read T (right q) - read T (right q)*read T (left q)‖ ≤ 4*δ := by
  have hr := sign_of_square ((h q).sign_star .snd) ((h q).sign_square .snd)
  have hh : ‖read T (right q)*read T (left q) - sign (T q) .pair‖ ≤ 2*δ := by
    rw [← (h q).pair_sign,← (h q).sign_comm]
    refine (mul_control (sign_norm (read_sign h _)) (sign_norm hr)).trans ?_
    linarith [hs _ _ _ (occurs_left q),hs _ _ _ (occurs_right q)]
  rw [norm_sub_rev] at hh
  exact (norm_sub_le_norm_sub_add_norm_sub _ (sign (T q) .pair) _).trans
    ((add_le_add (read_mul h hs q) hh).trans_eq (by ring))

theorem read_pair (h : ∀ q, Resolution 1 (T q)) (hs : Consistent T δ)
    (ht : third q = some (v,.pair)) :
    ‖read T (left q)*read T (right q) - read T v‖ ≤ 3*δ := by
  have hh := hs q .pair v (.inr (.inr ht))
  rw [norm_sub_rev] at hh
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (read_mul h hs q) hh).trans_eq (by ring))

theorem read_odd (h : ∀ q, Resolution 1 (T q)) (hs : Consistent T δ)
    (ht : third q = some (v,.odd)) :
    ‖read T (left q)*read T (right q) - (-read T v)‖ ≤ 3*δ := by
  have hh := hs q .odd v (.inr (.inr ht))
  rw [odd_sign,sub_neg_eq_add,add_comm,← sub_neg_eq_add] at hh
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (read_mul h hs q) hh).trans_eq (by ring))

end BoundaryDomains.Coupled
