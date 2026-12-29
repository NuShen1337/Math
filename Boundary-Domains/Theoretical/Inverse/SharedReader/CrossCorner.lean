import Theoretical.Inverse.SharedReader.CrossWord

/-! # Replacing the active part of the first question by the corner -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

variable {g : Board R} {K : R}

theorem Panel.middle_sa (h : Panel D δ K g) : star (middle g) = middle g :=
  (h.rows _).family.mark_sa _

theorem Panel.middle_sq (h : Panel D δ K g) : D.Close δ (middle g * middle g) K := by
  unfold middle
  rw [(h.rows _).family.square]
  exact ((h.rows _).gap h.corner).symm

theorem Panel.middle_in (h : Panel D δ K g) : K * middle g = middle g :=
  nest (h.rows _).inside ((h.rows _).family.mark_inside _)

theorem Panel.change_mass (h : Panel D δ K g) :
    D.Close (2*δ) (middle g * mass (g .r₁)) (mass (g .r₁) * middle g) := by
  have ht := ((h.rows .r₁).gap h.corner).right (middle g)
  rw [h.middle_in] at ht
  have hu := ht.adj
  rw [star_mul,sa (h.rows _).family.mass_proj,h.middle_sa] at hu
  exact (hu.symm.trans ht).weak (by linarith)

theorem Panel.axis_in (h : Panel D δ K g) (a : Answer) : K * g .r₁ a = g .r₁ a :=
  nest (h.rows _).inside ((h.rows _).family.select _ (mem_univ _))

theorem Scale.Close.half [Algebra ℂ R] (h : D.Close x (A+A) (B+B)) : D.Close x A B := by
  have he := h.scale (2:ℂ)⁻¹
  rwa [← two_smul ℂ A,← two_smul ℂ B,inv_smul_smul₀ (by norm_num : (2:ℂ)≠0),
    inv_smul_smul₀ (by norm_num : (2:ℂ)≠0)] at he

end BoundaryDomains.Free
