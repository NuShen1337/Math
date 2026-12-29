import Theoretical.Inverse.SharedReader.PortBounds

/-! # Control of both signed output projections -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

variable {g : Board R} {K : R}

theorem Scale.Close.signed_eq (h : D.Close x A B) (s : Bool) :
    D.Close x (signed s A) (signed s B) := by
  cases s
  · exact h
  · exact h.neg

omit [StarRing R] in
theorem signed_right (s : Bool) (X Y : R) : signed s X * Y = signed s (X*Y) := by
  cases s <;> simp [signed]

theorem Panel.double_output (h : Panel D δ K g) (s : Bool) :
    g .c₂ (false,s) + g .c₂ (false,s) =
    pick (g .c₂) .fst false + signed s (middle g * pick (g .c₂) .fst false) := by
  have hf := (h.rows .c₂).family
  rw [← hf.joint_rev,← add_mul,← two_smul ℕ,twice_pick,add_mul,signed_right,hf.inside]
  rfl

theorem Panel.close_pair (h : Panel D δ K g) :
    D.Close (2*δ) (pick (g .c₂) .fst false) (first g + second g) := by
  have he := (h.change ⟨.r₁,.snd,.c₂,.fst⟩ (by simp [contacts]) false).symm
  exact he.weak (by linarith)

theorem Panel.offdiag [Algebra ℂ R] (h : Panel D δ K g)
    (ha : D.Close (166*δ) (middle g * first g) U) :
    D.Close (386*δ) (middle g * pick (g .c₂) .fst false) (U + star U) := by
  have hb := ha.adj
  rw [star_mul,h.middle_sa,show star (first g)=first g from sa ((h.rows .r₁).family.proj _)] at hb
  have hc := h.close_pair.left (middle g)
  rw [mul_add] at hc
  exact (hc.trans (ha.add (h.swap_back.trans hb))).weak (by linarith)

end BoundaryDomains.Free
