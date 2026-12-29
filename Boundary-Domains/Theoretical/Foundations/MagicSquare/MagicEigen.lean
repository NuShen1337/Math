import Theoretical.Foundations.MagicSquare.JointProjection
import Theoretical.Foundations.MagicSquare.MagicLines
import Theoretical.Foundations.MagicSquare.MagicParity

/-! # The range of each local projection has the required three signs -/

noncomputable section
namespace BoundaryDomains.Magic

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

theorem joint_projection (c : Context) (a : Answer) : IsProjection (joint c a) :=
  projection_product (select_projection (observable_star c 0) (observable_square c 0) a.1)
    (select_projection (observable_star c 1) (observable_square c 1) a.2)
    (select_commute (first_commute c) _ _)

theorem first_sign (c : Context) (a : Answer) :
    observable c 0 * joint c a = withSign a.1 (joint c a) := by
  unfold joint
  rw [← mul_assoc,select_eigen (observable_square c 0),signed_mul]

theorem second_sign (c : Context) (a : Answer) :
    observable c 1 * joint c a = withSign a.2 (joint c a) := by
  unfold joint
  rw [← mul_assoc,(commute_select (first_commute c).symm a.1).eq,mul_assoc,
    select_eigen (observable_square c 1),mul_signed]

theorem third_sign (c : Context) (a : Answer) :
    observable c 2 * joint c a = withSign (signs c a 2) (joint c a) := by
  rw [third_equals,signed_mul,mul_assoc,second_sign,mul_signed,first_sign,
    signed_twice,signed_twice]
  change withSign ((oddLine c ^^ a.2) ^^ a.1) (joint c a) =
    withSign ((a.1 ^^ a.2) ^^ oddLine c) (joint c a)
  exact congrArg (fun b => withSign b (joint c a))
    ((by decide : ∀ x y z : Bool, ((x ^^ y) ^^ z) = ((z ^^ y) ^^ x)) _ _ _)

theorem cell_sign (c : Context) (a : Answer) (i : Fin 3) :
    board (cell c i) * joint c a = withSign (signs c a i) (joint c a) := by
  fin_cases i
  · exact first_sign _ _
  · exact second_sign _ _
  · exact third_sign _ _

theorem spectral_admissible (c : Context) (a : Answer) :
    spectralProduct c (signs c a) = joint c a :=
  right_accept (third_sign c a) (observable_star c 2) (joint_projection c a).hermitian

theorem spectral_excluded (c : Context) (f : Fin 3 → Bool)
    (h : (∏ k, spin (f k)) ≠ spin (oddLine c)) : spectralProduct c f = 0 := by
  let a : Answer := (f 0, f 1)
  have hn : f 2 ≠ signs c a 2 := by
    intro he
    have ht : f = signs c a := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · exact he
    exact h (ht.symm ▸ spin_product c a)
  have hz := congrArg Matrix.conjTranspose (rejects (third_sign c a) hn)
  rw [conjTranspose_zero,conjTranspose_mul,(joint_projection c a).hermitian,
    select_star (observable_star c 2)] at hz
  exact hz

theorem joint_complete (c : Context) : ∑ a, joint c a = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [joint,← Finset.mul_sum,select_sum,mul_one]

end BoundaryDomains.Magic
