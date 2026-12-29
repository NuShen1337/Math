import Theoretical.Foundations.Reader.AxisLaws
import Theoretical.Foundations.Reader.AxisTransport
import Theoretical.Foundations.Reader.ReaderSign

/-! # A full reader gives one partial isometry with both prescribed graphs -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}

theorem Resolution.answer_rev (h : Resolution K R) (s t : Bool) :
    R (s,t) = event R .snd t * event R .fst s := by
  have e := congrArg Matrix.conjTranspose (h.answer_eq s t)
  rwa [conjTranspose_mul,(h.proj _).hermitian,(h.event_proj _ _).hermitian,
    (h.event_proj _ _).hermitian] at e

theorem Complete.exchange (h : Complete K g) :
    sign g.c₂ .snd * g.r₁ (false,false) = g.r₁ (true,false) * sign g.c₂ .snd := by
  exact swap_axes h.row₁ (h.col₂.sign_right _) (h.col₂.sign_left _) h.middle_A h.middle_B _ _

theorem Complete.map (h : Complete K g) :
    AxisMap (g.r₁ (false,false)) (g.r₁ (true,false))
      (sign g.c₂ .snd * g.r₁ (false,false)) := by
  exact map_of_exchange (h.row₁.proj _) (h.row₁.answer_right _) (h.row₁.answer_right _)
    (h.col₂.sign_star _) (h.col₂.sign_square _) h.exchange

theorem Complete.outputs (h : Complete K g) (s : Bool) :
    g.c₂ (false,s) = graph (g.r₁ (false,false)) (g.r₁ (true,false))
      (sign g.c₂ .snd * g.r₁ (false,false)) s := by
  have hB : event g.c₂ .fst false = g.r₁ (false,false) + g.r₁ (true,false) :=
    (h.linkB.equal h.row₁ h.col₂ false).symm
  rw [h.col₂.answer_rev,h.col₂.event_eq .snd,Matrix.smul_mul,Matrix.add_mul,
    h.col₂.event_left,hB,flip_mul,h.map.swap (h.col₂.sign_star _) h.exchange rfl]
  rfl

theorem exact_read (h : Complete K g) :
    (g.r₁ (false,false)).rank = (g.r₁ (true,false)).rank ∧
    ∃ U : Square d, AxisMap (g.r₁ (false,false)) (g.r₁ (true,false)) U ∧
      ∀ s, g.c₂ (false,s) = graph (g.r₁ (false,false)) (g.r₁ (true,false)) U s := by
  exact ⟨h.map.ranks,_,h.map,h.outputs⟩

end BoundaryDomains.Reader
