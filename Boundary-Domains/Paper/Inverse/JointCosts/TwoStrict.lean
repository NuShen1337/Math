import Statement.Inverse.Realization.JointData
import Paper.Inverse.Assembly.Transfer

/-! # Synchronized witnesses in the rational and analytic pairs of fields -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem analytic_strict (G : SimpleGraph V) : strict .real G.Adj = strict .complex G.Adj := by
  refine le_antisymm (strict_le_complex _ _) (envelope_le le_rfl fun d hd P hp => ?_)
  obtain ⟨h,Y,hY,hy⟩ := Reaches.realify
    (show Reaches .complex G.Adj 0 (score P) d from ⟨hd,P,hp,le_rfl⟩)
  exact hy.trans (hY.le_envelope h)

theorem common_strict {ε : ℝ} (hr : Reaches .rational G.Adj 0
    (strict .rational G.Adj - ε) d) (hc : Reaches .complex G.Adj 0
    (strict .complex G.Adj - ε) d) (F : Coeff) :
    Reaches F G.Adj 0 (strict F G.Adj - ε) (2*d) := by
  have hd := hr.1
  have ha := hr.multiple (show 0 < 2*d by positivity) (dvd_mul_left _ _)
  cases F with
  | rational => exact ha
  | gaussian =>
    have he : strict .rational G.Adj = strict .gaussian G.Adj := rational_eq_gaussian _ le_rfl
    rw [← he]
    exact ha.of_rational _
  | real =>
    rw [analytic_strict,two_mul]
    exact hc.realify
  | complex => exact hc.multiple (by positivity) (dvd_mul_left _ _)

theorem common_near {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (h : ∀ᶠ n : ℕ in atTop, Reaches .rational G.Adj 0
      (strict .rational G.Adj - loss n) (i*2^n))
    (g : ∀ᶠ n : ℕ in atTop, Reaches .complex G.Adj 0
      (strict .complex G.Adj - loss n) (j*2^n)) : NearStrict G := by
  refine ⟨2*(i*j),by positivity,?_⟩
  filter_upwards [h,g] with n hr hc F
  rw [mul_assoc]
  refine common_strict (hr.multiple (by positivity) ?_) (hc.multiple (by positivity) ?_) F
  · exact Nat.mul_dvd_mul_right (dvd_mul_right _ _) _
  exact Nat.mul_dvd_mul_right (dvd_mul_left _ _) _

end BoundaryDomains.Joint
