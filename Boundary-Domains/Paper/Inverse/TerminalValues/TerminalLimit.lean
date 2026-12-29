import Paper.Inverse.TerminalValues.TerminalOrder
import Paper.Inverse.TracePacking.ProductOptimum
import Paper.Inverse.FiniteTrace.SourceFactor
import Paper.Inverse.Calibration.FullControl

/-! # The terminal maximum in the fixed tracial product -/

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

open Tracial Filter
variable [Fintype J] [Fintype S] [Fintype L] [Fintype V]
variable {A : Terminals I J S V} {B : ℕ} {H : SimpleGraph (A.Copies C B)}

theorem terminal_limit (hn : 4 ≤ Fintype.card I) (hb : C.cost*A.bill < B)
    (he : ∀ x y, H.Adj x y ↔ A.arc C B x y ∨ A.arc C B y x)
    (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop) :
    ∃ D : Scale (Tracial.Product w), (∀ X, D.tr X = (tau w X).re) ∧
      IsGreatest (A.bonuses C D) (soft .complex H.Adj - (B:ℝ)*controlSize J S L) := by
  have ht := fixed_factor w hw
  let _ := Free.scalar_star ht
  obtain ⟨D,hD,_⟩ := factor_model ht
  obtain ⟨P,hp,hu⟩ := factor_axis ht (show 1 ≤ Fintype.card I by omega)
  rw [← hD] at hu
  have hv : IsGreatest (values D.tr H.Adj) (soft .complex H.Adj) := by
    rw [show (D.tr : Tracial.Product w → ℝ) = fun X => (tau w X).re from funext hD]
    exact product_maximum w hw _
  exact ⟨D,hD,Terminals.ideal_value D hb he hp hu hv⟩

end BoundaryDomains.Free
