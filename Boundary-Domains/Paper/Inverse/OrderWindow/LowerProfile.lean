import Theoretical.Inverse.OrderWindow.ExactHeight
import Theoretical.Foundations.Tables.Endpoints

/-! # Uniform lower bound including the zero window -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem full_complex (h : Reaches F G.Adj z t d) :
    Reaches .complex G.Adj z t d := by
  obtain ⟨hd,P,hp,hs⟩ := h
  exact ⟨hd,P,hp.extend (fun _ _ => trivial),hs⟩

theorem lower_profile (h : LowerWindow L G q) :
    ∃ c : ℝ, 0 < c ∧ ∀ {F : Coeff} {D : ℕ} {z : ℝ}, 0 ≤ z →
      Reaches F G.Adj z q D → c*L.profile D ≤ z := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨s,hs,hb⟩ := positive_interval he
  let c := min a s
  have hc : 0 < c := lt_min ha hs
  refine ⟨c,hc,?_⟩
  intro F D z hz hh
  obtain ⟨hp,hp'⟩ := profile_interval L hh.1
  have hu : c*L.profile D ≤ s :=
    (mul_le_of_le_one_right hc.le hp').trans (min_le_right _ _)
  by_contra! hlt
  let w := (z+c*L.profile D)/2
  have hw : z < w := by unfold w; linarith
  have hw' : w < c*L.profile D := by unfold w; linarith
  obtain ⟨i,_,rfl,hi⟩ := hb w (hz.trans_lt hw) (hw'.le.trans hu) D
    (widen (full_complex hh) hw.le)
  apply hw'.not_ge
  rw [profile_multiple]
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (L.window_positive i).le).trans hi

end BoundaryDomains.Joint
