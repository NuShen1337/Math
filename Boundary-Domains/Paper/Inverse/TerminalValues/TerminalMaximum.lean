import Theoretical.Inverse.TerminalValues.CopyCounts
import Theoretical.Inverse.TerminalValues.ControlPayment
import Paper.Inverse.Calibration.MainRepair

/-! # Exact conversion to the optimum over terminals in ideal frames -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L H : Type} {F G : I → R} {b : ℝ}
variable {f : Frame I J} {M N : J → R} {Y : J → Bool → R} {v : I → R}
variable [Fintype I] {C : Layout I J S L} {X : Control I J S L → R}

variable [Fintype J] [Fintype S] [Fintype L] [Fintype V] [Algebra ℂ R] [StarModule ℂ R]
variable {A : Terminals I J S V} {B : ℕ} {H : SimpleGraph (A.Copies C B)}

theorem Terminals.ideal_value (D : Scale R) (hb : C.cost*A.bill < B)
    (he : ∀ x y, H.Adj x y ↔ A.arc C B x y ∨ A.arc C B y x)
    (hp : IsStarProjection P) (hu : Fintype.card I * D.tr P = 1)
    (hx : IsGreatest (values D.tr H.Adj) x) :
    IsGreatest (A.bonuses C D) (x-(B:ℝ)*controlSize J S L) := by
  have hle : ∀ y ∈ A.bonuses C D, y ≤ x-(B:ℝ)*controlSize J S L := by
    rintro _ ⟨Z,W,hz,hw,ha,rfl⟩
    have hv := hx.2 (Terminals.to_copies D he hz.valid hw ha)
    have hg : (controlSize J S L:ℝ) = C.fee (fun u => D.tr (Z u)) :=
      sub_eq_zero.mp hz.full
    rw [← hg] at hv
    linarith
  obtain ⟨Y,Z,hy,hz,ha,ht⟩ := Terminals.from_copies D he hx.1
  obtain ⟨Y',hh,hr⟩ := hy.repair hp hu
  obtain ⟨W,hw,hc,hq⟩ := Terminals.trim hz ha hr
  have hk : A.fee (fun i => D.tr (W i)) ∈ A.bonuses C D := ⟨Y',W,hh,hw,hc,rfl⟩
  have hj := ht.trans (Terminals.payment hb hy hq)
  exact ⟨(le_antisymm (hle _ hk) (by linarith)) ▸ hk,fun _ h => hle _ h⟩

end BoundaryDomains.Free
