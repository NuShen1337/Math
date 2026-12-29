import Theoretical.Inverse.SharedReader.SignedOutputs

/-! # Agreement on a left support controls two maps on their whole source -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L : Type} {F G : I → R} {b : ℝ}

theorem Scale.image_distance (D : Scale R) (hp : IsStarProjection P)
    (h : P*Y=Y) (ha : A*P=A) (hb : B*P=B) (he : A*Y=B*Y) :
    D.Close (D.tr P - D.rk Y) A B := by
  have ht : star Y*P=star Y := by simpa only [star_mul,sa hp] using congrArg star h
  have hg := D.rs_le ht
  have hf : P*D.rs (star Y)=D.rs (star Y) := by
    simpa only [star_mul,sa hp,sa (D.proj _)] using congrArg star hg
  have hv : star Y*star (A-B)=0 := by rw [← star_mul,sub_mul,he,sub_self,star_zero]
  have hw := congrArg star (D.kills _ _ hv)
  rw [star_mul,star_star,sa (D.proj _),star_zero,sub_mul,sub_eq_zero] at hw
  rw [← D.rank_star Y]
  exact D.agree hp (D.proj _) hf ha hb hw

theorem port_change [Algebra ℂ R] (h : D.Close x A B) (P Q : R) (s : Bool) :
    D.Close (2*x) (port P Q A s) (port P Q B s) := by
  have hv := ((D.near (P+Q) le_rfl).add ((h.add h.adj).signed_eq s)).scale (2:ℂ)⁻¹
  exact hv.weak (by linarith)

end BoundaryDomains.Free
