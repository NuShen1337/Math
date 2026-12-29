import Theoretical.Foundations.Reader.SignRules
import Theoretical.Foundations.Reader.LinkEvent

/-! # Two evaluations of the ordered word B H G D -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}

theorem link_of_sign (hr : Resolution K R) (hs : Resolution K S)
    (h : sign R c = sign S e) : Links R c S e := by
  refine link_of_equal hr hs fun s => ?_
  rw [hr.event_eq,hs.event_eq,h]

theorem Complete.middle_B (h : Complete K g) :
    sign g.c₂ .snd * sign g.r₁ .snd = sign g.r₁ .snd * sign g.c₂ .snd := by
  rw [h.linkB.sign_eq h.row₁ h.col₂,h.col₂.sign_comm]

theorem Complete.BH (h : Complete K g) :
    sign g.r₁ .snd * sign g.r₃ .snd = sign g.c₂ .snd := by
  rw [h.linkB.sign_eq h.row₁ h.col₂,h.linkH.sign_eq h.row₃ h.col₂,h.col₂.first_third]

theorem Complete.GD (h : Complete K g) :
    sign g.r₃ .fst * sign g.r₂ .fst = sign g.r₁ .fst := by
  rw [h.linkG.sign_eq h.row₃ h.col₁,h.linkD.sign_eq h.row₂ h.col₁,
    h.linkA.sign_eq h.row₁ h.col₁,h.col₁.third_second]

theorem Complete.HG (h : Complete K g) :
    sign g.r₃ .snd * sign g.r₃ .fst = -(sign g.r₁ .pair * sign g.r₂ .pair) := by
  rw [h.row₃.sign_comm,h.row₃.pair_sign,h.linkI.sign_eq h.row₃ h.col₃,odd_sign,
    h.linkC.sign_eq h.row₁ h.col₃,h.linkF.sign_eq h.row₂ h.col₃,h.col₃.pair_sign]

theorem Complete.middle_A (h : Complete K g) :
    sign g.c₂ .snd * sign g.r₁ .fst = -(sign g.r₁ .fst * sign g.c₂ .snd) := by
  calc
    _ = (sign g.r₁ .snd * sign g.r₃ .snd) * (sign g.r₃ .fst * sign g.r₂ .fst) := by
      rw [h.BH,h.GD]
    _ = sign g.r₁ .snd * (sign g.r₃ .snd * sign g.r₃ .fst) * sign g.r₂ .fst := by
      rw [Matrix.mul_assoc (sign g.r₁ .snd) _ (sign g.r₃ .fst * sign g.r₂ .fst),
        ← Matrix.mul_assoc (sign g.r₃ .snd),← Matrix.mul_assoc]
    _ = _ := by
      rw [h.HG,Matrix.mul_neg,Matrix.neg_mul,← Matrix.mul_assoc,h.row₁.second_third,
        Matrix.mul_assoc,h.row₂.third_first,h.linkE.sign_eq h.row₂ h.col₂]

end BoundaryDomains.Reader
