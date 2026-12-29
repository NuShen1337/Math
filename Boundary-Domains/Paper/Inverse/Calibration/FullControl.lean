import Paper.Inverse.Calibration.MainRepair
import Theoretical.Inverse.FactorDimension.FactorModel

/-! # The same repair bound expressed by support traces in a finite factor -/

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

variable [Fintype I] [Fintype J] [Fintype S] [Fintype L] [Algebra ℂ R] {τ : R → ℂ}

omit [Fintype I] [Fintype J] [Fintype S] [Fintype L] in
theorem scalar_star (h : Tracial.FiniteFactor τ) : StarModule ℂ R := by
  constructor
  intro z a
  rw [Algebra.smul_def,star_mul,h.scalarStar,Algebra.smul_def,Algebra.commutes]

theorem factor_repair (C : Layout I J S L) (hn : 4 ≤ Fintype.card I)
    (ht : Tracial.FiniteFactor τ) {X : Control I J S L → R} (h : C.Valid X) :
    ∃ (D : Scale R) (Z : Control I J S L → R), (∀ Y, D.tr Y = (τ Y).re) ∧ (∀ Y, CutAt τ Y (D.rs Y)) ∧
      C.Ideal D Z ∧ ∀ u, (τ (D.rs (X (C.exposed u) - Z (C.exposed u)))).re ≤
        C.cost * C.deficit D X := by
  let _ := scalar_star ht
  obtain ⟨D,hD,hr⟩ := factor_model ht
  obtain ⟨P,hp,hu⟩ := factor_axis ht (show 1 ≤ Fintype.card I by omega)
  rw [← hD] at hu
  obtain ⟨Z,hz,he⟩ := h.repair hp hu
  exact ⟨D,Z,hD,hr,hz,fun u => by rw [← hD]; exact he u⟩

end BoundaryDomains.Free
