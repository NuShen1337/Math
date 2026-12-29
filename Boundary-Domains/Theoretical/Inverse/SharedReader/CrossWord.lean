import Theoretical.Inverse.SharedReader.MiddleWord

/-! # Commutation and anticommutation in the occupied corner -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

variable {g : Board R} {K : R}

theorem Panel.comm (h : Panel D δ K g) :
    D.Close (8*δ) (middle g * mark (g .r₁) .snd) (mark (g .r₁) .snd * middle g) := by
  have he := h.linkB.left (middle g)
  unfold middle at he
  rw [(h.rows .c₂).family.exchange] at he
  exact (he.trans (h.linkB.right (middle g)).symm).weak (by linarith)

theorem Panel.anti (h : Panel D δ K g) :
    D.Close (40*δ) (middle g * mark (g .r₁) .fst) (-(mark (g .r₁) .fst * middle g)) := by
  have he := (h.BH.mul h.GD).symm
  rw [mul_assoc (mark _ _) _ (_ * mark (g .r₂) .fst),
    ← mul_assoc (mark (g .r₃) .snd),← mul_assoc] at he
  have hf := he.trans ((h.HG.left _).right _)
  have hr := (h.rows .r₂).family
  have hg : mark (g .r₂) .pair * mark (g .r₂) .fst = mark (g .r₂) .snd := by
    simpa only [star_mul,hr.mark_sa] using congrArg star hr.cancel_first
  rw [mul_neg,neg_mul,← mul_assoc,(h.rows .r₁).family.cancel_second,mul_assoc,hg] at hf
  exact (hf.trans (h.linkE.left _).neg).weak (by linarith)

end BoundaryDomains.Free
