import Theoretical.Inverse.SharedReader.NineCells

/-! # Two evaluations of the middle word -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

variable {g : Board R} {K : R}

theorem Panel.BH (h : Panel D δ K g) :
    D.Close (12*δ) (mark (g .r₁) .snd * mark (g .r₃) .snd) (middle g) := by
  have he := h.linkB.mul h.linkH
  rw [(h.rows .c₂).family.cancel_first] at he
  exact he.weak (by linarith [h.nonneg])

theorem Panel.GD (h : Panel D δ K g) :
    D.Close (12*δ) (mark (g .r₃) .fst * mark (g .r₂) .fst) (mark (g .r₁) .fst) := by
  have he := h.linkG.mul h.linkD
  have hf := (h.rows .c₁).family
  have hg : mark (g .c₁) .pair * mark (g .c₁) .snd = mark (g .c₁) .fst := by
    simpa only [star_mul,hf.mark_sa] using congrArg star hf.cancel_second
  rw [hg] at he
  exact (he.trans h.linkA.symm).weak (by linarith)

theorem Panel.HG (h : Panel D δ K g) :
    D.Close (12*δ) (mark (g .r₃) .snd * mark (g .r₃) .fst)
      (-(mark (g .r₁) .pair * mark (g .r₂) .pair)) := by
  rw [(h.rows .r₃).family.exchange,(h.rows .r₃).family.pair]
  have he := h.linkI
  rw [odd_mark,← (h.rows .c₃).family.pair] at he
  exact (he.trans (h.linkC.mul h.linkF).neg.symm).weak (by linarith)

end BoundaryDomains.Free
