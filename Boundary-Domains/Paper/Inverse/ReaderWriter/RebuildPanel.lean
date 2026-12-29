import Paper.Inverse.ReaderWriter.RelabelPanel
import Paper.Foundations.Reader.AxisPauli

/-! # A full reader with two prescribed signed graphs -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

variable [Algebra ℂ R] [StarModule ℂ R] {F : Quad R}

theorem build_panel (D : Scale R) (hf : Family F)
    (he : ∀ i, D.tr (F (false,false))=D.tr (F i))
    (hu : Between (F (false,false)) (F (true,false)) U) :
    ∃ g : Board R, g .r₁=F ∧ (∀ p, Family (g p)) ∧ (∀ p, mass (g p) = mass F) ∧
      conflict g ∧ ∀ s, g .c₂ (false,s) = port (F (false,false)) (F (true,false)) U s := by
  obtain ⟨V,hv,hp,ht⟩ := make_four D hf he hu
  obtain ⟨g,hg,ha,hb⟩ := Reader.realize axis4_row axis4_rank
    (axis4_map (false,false) (true,false))
  let L : Board R := fun p a => liftBlock V (g.answers p a)
  obtain ⟨hl,hm,hc⟩ := transport_grid hv hg
  have h₁ : L .r₁=F := by
    funext i
    change liftBlock V (g.r₁ i) = _
    rw [ha,axis4,lift_unit,hp]
  refine ⟨L,h₁,hl,?_,hc,?_⟩
  · intro p
    exact (hm p).trans ((hm .r₁).symm.trans (congrArg mass h₁))
  · intro s
    change liftBlock V (g.c₂ (false,s)) = _
    rw [hb,lift_port,hp,hp,ht]

end BoundaryDomains.Free
