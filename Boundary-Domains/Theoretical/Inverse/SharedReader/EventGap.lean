import Theoretical.Inverse.SharedReader.SurveySigns

/-! # Moving a positive or negative event between two questions -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

variable {F G : Quad R} {K : R} {c e : Cell}

theorem Seen.gap (h : Seen D δ K F) (hk : IsStarProjection K) :
    D.Close δ K (mass F) := by
  unfold Scale.Close
  rw [D.rank_proj (h.family.mass_proj.sub_of_mul_eq_right hk h.inside),map_sub]
  linarith [h.bound]

theorem Seen.contains (h : Seen D δ K F) (c : Cell) (s : Bool) :
    K*pick F c s = pick F c s :=
  nest h.inside (h.family.inside _ _)

theorem Seen.trim_event (h : Seen D δ K F) (hk : IsStarProjection K)
    (hp : IsStarProjection P) (he : K*P=P)
    (s : Bool) (hz : P * pick F c (!s)=0) : D.Close δ P (P * pick F c s) := by
  have ht := (h.gap hk).left P
  rw [flip hk hp he,← pick_sum F c,mul_add] at ht
  cases s <;> simp only [Bool.not_false,Bool.not_true] at hz
  · rwa [hz,add_zero] at ht
  · rwa [hz,zero_add] at ht

theorem Seen.change (h : Seen D δ K F) (g : Seen D δ K G) (hk : IsStarProjection K)
    (hz : ∀ s, pick F c s * pick G e (!s) = 0) (s : Bool) :
    D.Close (δ+δ) (pick F c s) (pick G e s) := by
  have h₁ := g.trim_event hk (h.family.event c s) (h.contains c s) s (hz s)
  have h₂ := h.trim_event hk (g.family.event e s) (g.contains e s) s
    (rev (h.family.event c (!s)) (g.family.event e s) (by simpa using hz (!s)))
  have h₃ := h₂.adj
  rw [star_mul,sa (h.family.event _ _),sa (g.family.event _ _)] at h₃
  exact h₁.trans h₃.symm

end BoundaryDomains.Free
