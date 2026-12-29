import Statement.Inverse.Processor.Registers
import Theoretical.Inverse.RewardModel.EntryClosure
import Theoretical.Foundations.Coefficients.Alignment

/-! # Matching the isometric columns by a unitary over the original field -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R Q K I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B X Y Z U P : R} {S : Subring R}
  {a b c s x y z r : ℝ} {t n k l : ℕ}

open Matrix
open scoped Matrix

theorem repair_matrix {d : ℕ} {F : Coeff} (D : Scale (Square d)) (X : Square d) (hx : Entries F X) :
    ∃ U, Entries F U ∧ U ∈ unitary _ ∧ D.rk (X-U) ≤ D.rk (star X*X-1) := by
  let P := D.rs (star X*X-1)
  let Q := 1-P
  have he : Entries F Q :=
    (Entries.one _).sub (Payment.support_entries D ((hx.star.mul hx).sub (Entries.one _)))
  have hg : star X*X*Q=Q := by
    have hh : (star X*X-1)*Q=0 := cut_zero (D.fixed _)
    rwa [sub_mul,one_mul,sub_eq_zero] at hh
  have hh : Qᴴ*Q=(X*Q)ᴴ*(X*Q) := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ X]
    exact congrArg (Qᴴ * ·) hg.symm
  obtain ⟨U,hu,h⟩ := Alignment.align he (hx.mul he) hh
  refine ⟨U.val,hu,U.property,D.rank_le (D.proj _) ?_⟩
  have hv : (X-U.val)*Q=0 := by rw [sub_mul,h,sub_self]
  unfold Q at hv
  rwa [mul_sub,mul_one,sub_eq_zero,eq_comm] at hv

theorem repair_subring {d : ℕ} (D : Scale (Square d)) (F : Coeff) :
    ∃ L : Subring (Square d), Payment.Closed D L ∧ Repairs D L ∧ ∀ X, X ∈ L ↔ Entries F X := by
  obtain ⟨L,hc,he⟩ := Payment.entry_subring D F
  refine ⟨L,hc,?_,he⟩
  intro X hx
  obtain ⟨U,hu,hg,hr⟩ := repair_matrix D X ((he _).mp hx)
  exact ⟨U,(he _).mpr hu,hg,hr⟩

end BoundaryDomains.Controller
