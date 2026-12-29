import Paper.Inverse.Divisibility.RankEquality
import Paper.Inverse.FieldList.CompiledProgram

/-! # The data columns certify divisibility without a change in the tested order -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader Program Factor Short
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable [Fintype J]

variable {L : J → Row V}

theorem full_data_at {P : Table (Node L) d} {X : Table J d}
    (h : Fits F (sharpEdge L) z (Sum.elim P X))
    (hz : 0 ≤ z) (ht : z ≤ 1/2^102) (hm : 0 < m) (he : d = 11*m)
    (hs : (quota L (2^240):ℝ) ≤ score (Sum.elim P X ∘ sharpName L (2^240))) :
    ∀ j, (X j).rank = m := by
  subst d
  exact full_data h hz ht hm hs

theorem order_divides (j : J) (hd : 0 < d) (hz : 0 ≤ z) (ht : z ≤ 1/2^102)
    (hs : (quota L (2^240):ℝ) ≤ optimum F (sharpGraph L (2^240)) d z) : 11 ∣ d := by
  obtain ⟨P,X,hp,he⟩ := named_optimum F L (2^240) d hz
  let Q i := amplify 11 (P i)
  let Y j := amplify 11 (X j)
  have eq : Sum.elim Q Y = fun i => amplify 11 (Sum.elim P X i) := by
    funext i
    cases i <;> rfl
  have hq : Fits F (sharpEdge L) z (Sum.elim Q Y) := by rw [eq]; exact hp.amplified _
  have hv : score (Sum.elim Q Y ∘ sharpName L (2^240)) =
      score (Sum.elim P X ∘ sharpName L (2^240)) := by
    rw [eq]
    exact amplify_score (copy_fits hp (sharpName L _)) (by decide : 0 < 11)
  have hg := full_data_at hq hz ht hd (mul_comm _ _) (hs.trans_eq (hv.trans he).symm) j
  exact ⟨(X j).rank,hg.symm.trans ((amplify_rank 11 (hp.proj (.inr j))).trans (mul_comm _ _))⟩

end BoundaryDomains.Compiler
