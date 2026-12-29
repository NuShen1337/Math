import Paper.Inverse.Calibration.TestTable

/-! # Uniform error bound on all exposed labels -/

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

variable [Fintype I] [Fintype J] [Fintype S] [Fintype L] [Algebra ℂ R] [StarModule ℂ R]
variable {C : Layout I J S L} {X : Control I J S L → R}

omit [Fintype S] [Fintype L] [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] in
theorem Layout.cost_bound (C : Layout I J S L) (hd : 0 ≤ δ) :
    let b := (fixCost (Fintype.card I) C.levels:ℝ) * δ
    b ≤ C.cost * δ ∧ 107*δ+2*Fintype.card I*b ≤ C.cost * δ := by
  intro b
  have he : (C.cost:ℝ)*δ = (107*δ+2*Fintype.card I*b)+b := by
    unfold cost b
    push_cast
    ring
  rw [he]
  have hb : 0 ≤ b := by unfold b; positivity
  exact ⟨le_add_of_nonneg_left (by positivity),le_add_of_nonneg_right hb⟩

theorem Layout.Valid.repair (h : C.Valid X) (hp : IsStarProjection P)
    (hu : Fintype.card I * D.tr P = 1) :
    ∃ Z, C.Ideal D Z ∧ ∀ u, D.Close (C.cost * C.deficit D X)
      (X (C.exposed u)) (Z (C.exposed u)) := by
  have hd := (h.charge D).1
  obtain ⟨F,M,hn,ha⟩ := h.iterate le_rfl hp hu C.levels
  obtain ⟨Z,hz,hf,hg,ht⟩ := Layout.materialize hn.balanced hn.maps ha
  obtain ⟨h₁,h₂⟩ := C.cost_bound hd
  refine ⟨Z,hz,?_⟩
  rintro (i|⟨j,s⟩|a)
  · change D.Close _ (axis (main X) i) (axis (main Z) i)
    rw [hf]
    exact (hn.axes i).weak h₁
  · change D.Close _ (socket (main X) j s) (socket (main Z) j s)
    rw [hg]
    exact (hn.graphs j s).weak h₁
  · change D.Close _ (C.test X a) (C.test Z a)
    rw [ht]
    exact (hn.sign h (by positivity) a).weak h₂

end BoundaryDomains.Free
