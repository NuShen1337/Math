import Theoretical.Inverse.Dimension.EqualizeMap
import Theoretical.Inverse.Dimension.CutFamily

/-! # A partial isometry agreeing on the kernel of the Gram defect -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

theorem Scale.polar (D : Scale R) (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (hc : D.tr P=D.tr Q) (ha : A*P=A) (hb : Q*A=A)
    (h : D.Close x (star A*A) P) :
    ∃ U, Between P Q U ∧ D.Close x A U := by
  obtain ⟨E,he,hs,hd,ht⟩ := D.constrain hp ((D.rank_right _ _).trans h :
    D.rk ((star A*A-P)*P) ≤ x)
  rw [sub_mul,hs,sub_eq_zero] at hd
  have hu : star (A*E)*(A*E)=E := by
    rw [star_mul,sa he,mul_assoc,← mul_assoc (star A),hd,sq he]
  obtain ⟨hf,hv,_⟩ := D.image he hu
  have hg : Q*(A*E*star (A*E))=A*E*star (A*E) := by rw [← mul_assoc,← mul_assoc,hb]
  obtain ⟨U,hi,hj⟩ := D.extend hp hq he hf hv hs hg hc
  exact ⟨U,hi,(D.agree hp he hs ha hi.src hj.symm).weak (by linarith)⟩

end BoundaryDomains.Free
