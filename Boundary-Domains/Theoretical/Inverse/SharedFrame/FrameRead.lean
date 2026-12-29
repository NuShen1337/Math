import Theoretical.Inverse.SharedFrame.RayAverage
import Theoretical.Inverse.Dimension.EqualFrame
import Statement.Inverse.SharedFrame.FrameIdeal

/-! # One balanced family and a free partial isometry at each reader -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L : Type} {F G : I → R} {b : ℝ}

variable [Fintype I] [Fintype J] {f : Frame I J} {X : Label I J → R}

omit [Ring R] [StarRing R] [Fintype J] in
theorem common_size {x y : ℝ} (hx : Fintype.card I*x=1)
    (hy : Fintype.card I*y=1) : x=y := by
  exact mul_left_cancel₀ (show (Fintype.card I:ℝ)≠0 by
    intro he
    rw [he,zero_mul] at hx
    exact zero_ne_one hx) (hx.trans hy.symm)

omit [Fintype J] in
theorem Balanced.equal (h : Balanced D F) (i j : I) : D.tr (F i) = D.tr (F j) :=
  common_size (h.amount i) (h.amount j)

theorem Frame.Valid.read [Algebra ℂ R] (h : f.Valid X)
    (he : f.loss D X ≤ δ) (hp : IsStarProjection P) (hu : Fintype.card I * D.tr P=1) :
    ∃ (F : I → R) (U : J → R), Balanced D F ∧ f.Maps F U ∧
      (∀ i, D.Close (107*δ) (axis X i) (F i)) ∧
      ∀ j s, D.Close (42120*δ) (socket X j s) (port (F (f.src j)) (F (f.tgt j)) (U j) s) := by
  obtain ⟨F,hf,hg,ht,hc⟩ := D.equalize h.family hp hu
  have hm : Balanced D F := ⟨hf,hg,fun i => by rw [ht,hu]⟩
  have hv (i : I) := (hc i).weak (h.average he hu i)
  have hd : 0 ≤ 107 * δ := mul_nonneg (by norm_num) ((h.costs D).1.trans he)
  choose U hU hclose using fun j => (h.panels he j).repair
    (hf.proj (f.src j)) (hf.proj (f.tgt j)) (hm.equal _ _)
    (hv (f.src j)) (hv (f.tgt j)) hd
  exact ⟨F,U,hm,⟨hU⟩,hv,fun j s => (hclose j s).weak (by linarith)⟩

end BoundaryDomains.Free
