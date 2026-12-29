import Theoretical.Inverse.Payment.TrimAnswer

/-! # One charge per oriented edge and per label -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

theorem Closed.trim [Fintype I] (hc : Closed D L) {f : I → R} (h : Cells P f)
    (hf : ∀ i, f i ∈ L) (e : Finset (I × I)) :
    ∃ g : I → R, (∀ i, g i ∈ L) ∧ (∀ i, IsStarProjection (g i)) ∧
      (∀ i, P*g i=g i) ∧ (∀ i, f i*g i=g i) ∧ (∀ i, g i*f i=g i) ∧
      (∀ a ∈ e, g a.1*g a.2=0) ∧
      ∑ i, D.rk (f i) ≤ ∑ i, D.tr (g i) + defects D f + clashes D f e := by
  choose g hg ht hp hv he hl using hc.trim_one h hf e
  have hw (i : I) : g i*f i=g i := by
    simpa only [star_mul,h.adjoint i,sa (ht i)] using congrArg star (hv i)
  refine ⟨g,hg,ht,hp,hv,hw,?_,?_⟩
  · intro a ha
    rw [← hw a.1,mul_assoc,he a.2 a ha rfl,mul_zero]
  · have ha := sum_le_sum (s:=univ) (fun i _ => hl i)
    rw [sum_add_distrib,sum_add_distrib,
      sum_fiberwise e Prod.snd (fun a => D.rk (f a.1 * f a.2))] at ha
    exact ha

end BoundaryDomains.Payment
