import Theoretical.Inverse.CommonKernel.JointContactRead
import Theoretical.Inverse.CommonKernel.FrameRecovery
import Paper.Inverse.Calibration.TestTable

/-! # Writing all contacts on a single ideal frame for any prescribed tuple -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

variable [Fintype J] {δ : Scale (Square D)}

theorem Columns.balanced (C : Columns L D d) (hδ : δ.tr = matrixTr D)
    (he : D = Fintype.card (Location L) * d) (hd : 0 < d) :
    Balanced δ C.axis := by
  refine ⟨⟨?_,?_⟩,C.total,?_⟩
  · intro i
    apply matrix_proj.mpr
    rw [axis]
    exact ⟨by rw [conjTranspose_mul,conjTranspose_conjTranspose],
      by rw [Matrix.mul_assoc,← Matrix.mul_assoc (C.col i)ᴴ,C.norm,Matrix.one_mul]⟩
  · intro i j h
    rw [axis,axis,Matrix.mul_assoc,← Matrix.mul_assoc (C.col i)ᴴ,C.pair i j h,Matrix.zero_mul,
      Matrix.mul_zero]
  · intro i
    rw [hδ]
    change (Fintype.card (Location L):ℝ) * ((C.axis i).trace.re / D) = 1
    rw [← mul_div_assoc,axis,trace_mul_comm,C.norm,trace_one,Fintype.card_fin,Complex.natCast_re,
      show (D:ℝ) = Fintype.card (Location L) * (d:ℝ) by exact_mod_cast he]
    exact div_self (by positivity)

variable [Fintype V]

theorem Wiring.write (S : Wiring L) (hδ : δ.tr = matrixTr D)
    (he : D = Fintype.card (Location L) * d) (hd : 0 < d)
    (C : Columns L D d) {X : Table V d} (hx : Feasible .complex X) :
    ∃ Z : Labeling L → Square D, S.design.Ideal δ Z ∧
      ∀ T : Square D, (terminal L).contactsOK S.design Z (fun _ => T) ↔
        ∃ K : Block ℂ d D, T = C.lift X * K ∧ ∀ j, eval X (L j) * K = 0 := by
  obtain ⟨Z,hZ,hz,hs,ht⟩ := Layout.materialize (C:=S.design)
    (C.balanced hδ he hd) (C.maps S hx) (C.reader_pins S X)
  exact ⟨Z,hZ,C.contacts S hx hz hs ht⟩

end BoundaryDomains.Common
